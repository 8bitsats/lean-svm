/-
  LeanSVM.Verify.World
  Shared multi-transaction Solana world model (`executeTxn`, `WorldStep`, `WorldTrace`,
  `dispatch_preserves_of_handlers`, `worldTrace_preserves`, A5/C12) AND generic
  token-ledger conservation theorem (`vault_delta_eq_signed_transfers`, C13).

  Design discipline (strictly anti-circular):
  - `WorldStep` enforces ONLY real Solana/Agave runtime rules (transaction atomicity,
    account ownership isolation, SPL Token v1 PDA authority non-debit, non-decreasing slot).
  - External transactions may freely mutate oracle accounts, user token balances, third-party
    DEX state, and donate unsolicited tokens to vaults.
  - Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]` only).
-/
import LeanSVM.Verify.Cpi

namespace LeanSVM.Verify

/-! ### 1. Atomic Solana Transaction Execution & Opcode Dispatch (A5/C12) -/

/-- Execute one Solana transaction against entrypoint `prog` on serialized buffer `input`:
    commits `s'` on `.ok () s'`, and atomically reverts to `s` on `.err _ _`. -/
def executeTxn (prog : Ptr → SolanaM Unit) (input : Ptr) (s : SvmState) : SvmState :=
  match prog input s with
  | .ok () s' => s'
  | .err _ _  => s

/-- Atomic transaction invariant preservation: if every succeeding execution of `prog input`
    preserves `Inv`, then `executeTxn prog input` ALWAYS preserves `Inv` (including on error!). -/
theorem executeTxn_preserves {prog : Ptr → SolanaM Unit} {Inv : SvmState → Prop}
    (hOk : ∀ input s s', Inv s → prog input s = .ok () s' → Inv s')
    (input : Ptr) (s : SvmState) (hInv : Inv s) :
    Inv (executeTxn prog input s) := by
  unfold executeTxn
  cases h : prog input s with
  | err _ _ => exact hInv
  | ok u s' => cases u; exact hOk input s s' hInv h

/-- Generic opcode-dispatch combinator: looks up `tag` in `handlers` and executes the matching
    handler, failing with `unknownErr` if no handler matches. -/
def dispatchTag (handlers : List (UInt8 × SolanaM Unit)) (tag : UInt8)
    (unknownErr : UInt64 := Err.invalidInstructionData) : SolanaM Unit :=
  match handlers.find? (fun p => p.1 == tag) with
  | some (_, h) => h
  | none        => SolanaM.fail unknownErr

/-- **THEOREM (`dispatchTag_preserves_of_handlers`, A5/C12)**:
    If every handler `(t, h) ∈ handlers` preserves `Inv` on `.ok ()`, then `dispatchTag handlers tag`
    preserves `Inv` for EVERY `tag : UInt8` (including all unknown opcodes, which fail cleanly)! -/
theorem dispatchTag_preserves_of_handlers
    (handlers : List (UInt8 × SolanaM Unit))
    (Inv : SvmState → Prop)
    (hAll : ∀ entry ∈ handlers, ∀ s s', Inv s → entry.2 s = .ok () s' → Inv s')
    (tag : UInt8) (unknownErr : UInt64 := Err.invalidInstructionData)
    (s s' : SvmState) (hInv : Inv s)
    (hok : dispatchTag handlers tag unknownErr s = .ok () s') :
    Inv s' := by
  unfold dispatchTag at hok
  cases hf : handlers.find? (fun p => p.1 == tag) with
  | none => rw [hf] at hok; unfold SolanaM.fail at hok; cases hok
  | some entry =>
    rw [hf] at hok
    exact hAll entry (List.mem_of_find?_eq_some hf) s s' hInv hok

/-- Generic dispatch-preservation lemma for any program `prog` that parses an opcode `tag` via
    a pure parser `parseTag` and then dispatches via `dispatchTag`. -/
theorem parseAndDispatch_preserves
    (parseTag : Ptr → SolanaM UInt8)
    (hPure : ∀ input, PureM (parseTag input))
    (handlers : Ptr → List (UInt8 × SolanaM Unit))
    (Inv : SvmState → Prop)
    (hAll : ∀ input, ∀ entry ∈ handlers input, ∀ s s', Inv s → entry.2 s = .ok () s' → Inv s')
    (unknownErr : UInt64 := Err.invalidInstructionData)
    (input : Ptr) (s s' : SvmState) (hInv : Inv s)
    (hok : (do let tag ← parseTag input; dispatchTag (handlers input) tag unknownErr) s = .ok () s') :
    Inv s' := by
  rcases (bind_ok_iff _ _ () s s').mp hok with ⟨tag, s1, hp, hd⟩
  have hs1 : s1 = s := hPure input s tag s1 hp
  rw [hs1] at hd
  exact dispatchTag_preserves_of_handlers (handlers input) Inv (hAll input) tag unknownErr s s' hInv hd

/-! ### 2. Shared Multi-Transaction Solana World & Trace Induction (A5/C12) -/

/-- Configuration of a verified Solana program embedded in the multi-transaction Solana world.
    Contains ONLY structural deployment identities (zero invariant conclusions!). -/
structure WorldConfig where
  /-- Program ID of the verified protocol. -/
  progId       : Pubkey
  /-- Actual `SolanaM` entrypoint (`dispatch`) executed on each target transaction. -/
  entrypoint   : Ptr → SolanaM Unit
  /-- Predicate identifying memory addresses belonging to accounts owned by `progId`. -/
  ownedAddrs   : UInt64 → Prop
  /-- Pointer to the protocol vault's SPL Token account data (optional: set to any ptr if unused). -/
  vaultTokData : Ptr
  /-- PDA authority controlling debits from `vaultTokData`. -/
  vaultAuth    : Pubkey

/-- **Single-Step Solana World Transition (`WorldStep`, A5/C12)**:
    Models ALL valid transitions of the Solana blockchain between transactions:
    1. `targetTx`: executes the ACTUAL `cfg.entrypoint` on arbitrary `input` with atomic revert.
    2. `tick`: Solana consensus slot advance (`s'.slot ≥ s.slot`, memory unchanged).
    3. `externalTx`: arbitrary transaction to ANY other on-chain program (oracle update, DEX trade,
       user transfer, unsolicited SPL donation to the vault) constrained ONLY by Solana's
       runtime-enforced account ownership rule (`ownedAddrs` unchanged) and SPL Token v1 PDA
       authority rule (foreign programs cannot debit `vaultTokData`, though donations ARE allowed!). -/
inductive WorldStep (cfg : WorldConfig) : SvmState → SvmState → Prop where
  | targetTx (input : Ptr) (s : SvmState) :
      WorldStep cfg s (executeTxn cfg.entrypoint input s)
  | tick {s s' : SvmState}
      (hSlot : s.slot.toNat ≤ s'.slot.toNat)
      (hMem  : s'.mem = s.mem)
      (hMeta : s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧
               s'.callerProgramId = s.callerProgramId) :
      WorldStep cfg s s'
  | externalTx {s s' : SvmState}
      (hOwned : ∀ x, cfg.ownedAddrs x → s'.mem x = s.mem x)
      (hNoVaultDebit : (splBalance s cfg.vaultTokData).toNat ≤ (splBalance s' cfg.vaultTokData).toNat)
      (hSlot : s.slot.toNat ≤ s'.slot.toNat)
      (hCpi  : s'.cpiHandler = s.cpiHandler) :
      WorldStep cfg s s'

/-- Arbitrary finite multi-transaction trace (`WorldTrace`, reflexive-transitive closure of `WorldStep`). -/
inductive WorldTrace (cfg : WorldConfig) : SvmState → SvmState → Prop where
  | refl (s : SvmState) : WorldTrace cfg s s
  | step {s0 s1 s2 : SvmState}
      (hTr : WorldTrace cfg s0 s1)
      (hStep : WorldStep cfg s1 s2) :
      WorldTrace cfg s0 s2

theorem WorldTrace.single {cfg : WorldConfig} {s0 s1 : SvmState}
    (h : WorldStep cfg s0 s1) : WorldTrace cfg s0 s1 :=
  WorldTrace.step (WorldTrace.refl s0) h

theorem WorldTrace.trans {cfg : WorldConfig} {s0 s1 s2 : SvmState}
    (h1 : WorldTrace cfg s0 s1) (h2 : WorldTrace cfg s1 s2) :
    WorldTrace cfg s0 s2 := by
  induction h2 with
  | refl => exact h1
  | step _ hstep ih => exact WorldTrace.step ih hstep

/-- **THEOREM (`worldTrace_preserves`, A5/C12 — Master Multi-Tx Preservation)**:
    Discharge invariant preservation across ARBITRARY interleaved multi-transaction traces
    (target transactions + slot ticks + arbitrary adversarial external transactions) by proving:
    1. `hTarget`: every succeeding `cfg.entrypoint input` preserves `Inv`,
    2. `hTick`: slot advance with unchanged memory preserves `Inv`,
    3. `hExt`: external transactions respecting `ownedAddrs` and non-debit of `vaultTokData` preserve `Inv`.
    Atomic error-revert is discharged automatically! -/
theorem worldTrace_preserves {cfg : WorldConfig} {Inv : SvmState → Prop}
    (hTarget : ∀ input s s', Inv s → cfg.entrypoint input s = .ok () s' → Inv s')
    (hTick : ∀ s s', Inv s → s.slot.toNat ≤ s'.slot.toNat → s'.mem = s.mem →
      s'.stackSp = s.stackSp ∧ s'.cpiHandler = s.cpiHandler ∧ s'.callerProgramId = s.callerProgramId →
      Inv s')
    (hExt : ∀ s s', Inv s → (∀ x, cfg.ownedAddrs x → s'.mem x = s.mem x) →
      (splBalance s cfg.vaultTokData).toNat ≤ (splBalance s' cfg.vaultTokData).toNat →
      s.slot.toNat ≤ s'.slot.toNat → s'.cpiHandler = s.cpiHandler → Inv s')
    {s0 sN : SvmState} (hTr : WorldTrace cfg s0 sN) (hInit : Inv s0) :
    Inv sN := by
  induction hTr with
  | refl => exact hInit
  | step _ hStep ih =>
    cases hStep with
    | targetTx input => exact executeTxn_preserves hTarget input _ ih
    | tick hSlot hMem hMeta => exact hTick _ _ ih hSlot hMem hMeta
    | externalTx hOwn hNoDeb hSlot hCpi => exact hExt _ _ ih hOwn hNoDeb hSlot hCpi

/-- **THEOREM (`worldTrace_monotonic`, A5/C12)**:
    If a metric `f : SvmState → Nat` is non-decreasing on every `WorldStep`, it is non-decreasing
    across any `WorldTrace`. -/
theorem worldTrace_monotonic {cfg : WorldConfig} (f : SvmState → Nat)
    (hStep : ∀ s s', WorldStep cfg s s' → f s ≤ f s')
    {s0 sN : SvmState} (hTr : WorldTrace cfg s0 sN) :
    f s0 ≤ f sN := by
  induction hTr with
  | refl => exact Nat.le_refl _
  | step _ hs ih => exact Nat.le_trans ih (hStep _ _ hs)

/-! ### 3. Generic Token-Ledger Conservation (`vault_delta_eq_signed_transfers`, C13) -/

/-- A single signed SPL Token transfer event affecting a vault token account. -/
inductive VaultTransfer where
  | credit (amt : UInt64)
  | debit  (amt : UInt64)
  deriving DecidableEq, Repr

/-- Exact signed integer delta of a single `VaultTransfer`. -/
def VaultTransfer.delta : VaultTransfer → Int
  | .credit amt => (amt.toNat : Int)
  | .debit  amt => - (amt.toNat : Int)

/-- Exact signed integer sum of a list of `VaultTransfer`s. -/
def netTransferDelta : List VaultTransfer → Int
  | [] => 0
  | t :: rest => t.delta + netTransferDelta rest

/-- A trace of intermediate states witnessing that every state transition from `s0` to `sN`
    either leaves `splBalance vaultTokData` unchanged (program-owned state writes) OR applies
    a checked SPL Token transfer event (`credit` / `debit`) to `vaultTokData`. -/
inductive VaultLedgerTrace (vaultTokData : Ptr) :
    SvmState → SvmState → List VaultTransfer → Prop where
  | refl (s : SvmState) : VaultLedgerTrace vaultTokData s s []
  | noVaultWrite {s0 s1 s2 : SvmState} {ts : List VaultTransfer}
      (hSame : splBalance s1 vaultTokData = splBalance s0 vaultTokData)
      (hRest : VaultLedgerTrace vaultTokData s1 s2 ts) :
      VaultLedgerTrace vaultTokData s0 s2 ts
  | creditStep {s0 s1 s2 : SvmState} {amt : UInt64} {ts : List VaultTransfer}
      (hNoOv : (splBalance s0 vaultTokData).toNat + amt.toNat < 2 ^ 64)
      (hUpd  : splBalance s1 vaultTokData = splBalance s0 vaultTokData + amt)
      (hRest : VaultLedgerTrace vaultTokData s1 s2 ts) :
      VaultLedgerTrace vaultTokData s0 s2 (.credit amt :: ts)
  | debitStep {s0 s1 s2 : SvmState} {amt : UInt64} {ts : List VaultTransfer}
      (hBal  : amt.toNat ≤ (splBalance s0 vaultTokData).toNat)
      (hUpd  : splBalance s1 vaultTokData = splBalance s0 vaultTokData - amt)
      (hRest : VaultLedgerTrace vaultTokData s1 s2 ts) :
      VaultLedgerTrace vaultTokData s0 s2 (.debit amt :: ts)

/-- Bridge: any `WritesWithin R m` step whose write region `R` is disjoint from the 8-byte
    `splBalance` word `[AccountView.dataPtr vaultTok + 64, +8)` produces a `noVaultWrite` step! -/
theorem splBalance_preserved_of_writesWithin {α : Type} {R : UInt64 → Prop} {m : SolanaM α}
    (hw : WritesWithin R m) {s s' : SvmState} {a : α} (hok : m s = .ok a s')
    {vaultTok : AccountView} (hNW : (AccountView.dataPtr vaultTok + SPL_TOKEN_AMOUNT_OFF).toNat + 8 ≤ 2 ^ 64)
    (hDisj : ∀ x, inSpan (AccountView.dataPtr vaultTok + SPL_TOKEN_AMOUNT_OFF) 8 x → ¬ R x) :
    splBalance s' vaultTok = splBalance s vaultTok :=
  WritesWithin.readU64_outside hw hok hNW hDisj

/-- **THEOREM (`vault_delta_eq_signed_transfers`, C13 — Master Token-Ledger Conservation)**:
    For ANY handler execution decomposed into program-state writes (disjoint from `vaultTokData+64`)
    and checked SPL Token `credit`/`debit` transfers on `vaultTokData`, the exact integer change in
    `splBalance vaultTokData` equals `netTransferDelta transfers`! -/
theorem vault_delta_eq_signed_transfers {vaultTokData : Ptr}
    {sInit sFinal : SvmState} {transfers : List VaultTransfer}
    (hTr : VaultLedgerTrace vaultTokData sInit sFinal transfers) :
    ((splBalance sFinal vaultTokData).toNat : Int) - ((splBalance sInit vaultTokData).toNat : Int) =
      netTransferDelta transfers := by
  induction hTr with
  | refl s =>
    simp [netTransferDelta]
  | noVaultWrite hSame _ ih =>
    rw [hSame] at ih
    exact ih
  | @creditStep s0 s1 s2 amt ts hNoOv hUpd _ ih =>
    have hNat : (splBalance s1 vaultTokData).toNat = (splBalance s0 vaultTokData).toNat + amt.toNat := by
      rw [hUpd, u64_add_toNat_noWrap hNoOv]
    simp only [netTransferDelta, VaultTransfer.delta]
    omega
  | @debitStep s0 s1 s2 amt ts hBal hUpd _ ih =>
    have hNat : (splBalance s1 vaultTokData).toNat = (splBalance s0 vaultTokData).toNat - amt.toNat := by
      rw [hUpd, u64_sub_toNat_noWrap hBal]
    simp only [netTransferDelta, VaultTransfer.delta]
    omega

/-- One-line corollary for a single deposit (`credit amt`): `bal' = bal + amt`. -/
theorem vault_delta_single_credit {vaultTokData : Ptr} {s0 s1 : SvmState} {amt : UInt64}
    (hTr : VaultLedgerTrace vaultTokData s0 s1 [.credit amt]) :
    (splBalance s1 vaultTokData).toNat = (splBalance s0 vaultTokData).toNat + amt.toNat := by
  have h := vault_delta_eq_signed_transfers hTr
  simp only [netTransferDelta, VaultTransfer.delta] at h
  omega

/-- One-line corollary for a single withdrawal (`debit amt`): `bal' + amt = bal`. -/
theorem vault_delta_single_debit {vaultTokData : Ptr} {s0 s1 : SvmState} {amt : UInt64}
    (hTr : VaultLedgerTrace vaultTokData s0 s1 [.debit amt]) :
    (splBalance s1 vaultTokData).toNat + amt.toNat = (splBalance s0 vaultTokData).toNat := by
  have h := vault_delta_eq_signed_transfers hTr
  simp only [netTransferDelta, VaultTransfer.delta] at h
  omega

/-- Concrete non-vacuity witness for `WorldTrace` and `VaultLedgerTrace`:
    a real 2-step trace (slot tick + external donation) is reachable and preserves solvency! -/
theorem worldTrace_non_vacuous_witness :
    let cfg : WorldConfig :=
      { progId := ⟨1, 2, 3, 4⟩
        entrypoint := fun _ => pure ()
        ownedAddrs := inSpan 0x400000000 128
        vaultTokData := 0x400001000
        vaultAuth := ⟨5, 6, 7, 8⟩ }
    let s0 := SvmState.empty
    let s1 := { s0 with slot := 10 }
    let s2 := s1.writeU64 (AccountView.dataPtr cfg.vaultTokData + SPL_TOKEN_AMOUNT_OFF) 500
    WorldTrace cfg s0 s2 ∧
    VaultLedgerTrace cfg.vaultTokData s0 s2 [.credit 500] := by
  dsimp only
  constructor
  · apply WorldTrace.step (s1 := { SvmState.empty with slot := 10 })
    · apply WorldTrace.single
      exact WorldStep.tick (by decide) rfl ⟨rfl, rfl, rfl⟩
    · apply WorldStep.externalTx
      · intro x hx
        exact mem_writeU64_outside_span _ _ x 500 (by decide)
          (not_inSpan_of_spansDisjoint (by unfold spansDisjoint; right; decide) hx)
      · unfold splBalance
        rw [SvmState.readU64_writeU64_same]
        have h0 : ({ SvmState.empty with slot := 10 }).readU64 (AccountView.dataPtr 0x400001000 + SPL_TOKEN_AMOUNT_OFF) = 0 := rfl
        dsimp only
        rw [h0]; decide
      · exact Nat.le_refl _
      · rfl
  · apply VaultLedgerTrace.noVaultWrite (s1 := { SvmState.empty with slot := 10 }) (by rfl)
    apply VaultLedgerTrace.creditStep (amt := 500)
      (s1 := ({ SvmState.empty with slot := 10 }).writeU64 (AccountView.dataPtr 0x400001000 + SPL_TOKEN_AMOUNT_OFF) 500)
    · unfold splBalance
      have h0 : ({ SvmState.empty with slot := 10 }).readU64 (AccountView.dataPtr 0x400001000 + SPL_TOKEN_AMOUNT_OFF) = 0 := rfl
      rw [h0]; decide
    · unfold splBalance
      rw [SvmState.readU64_writeU64_same]
      have h0 : ({ SvmState.empty with slot := 10 }).readU64 (AccountView.dataPtr 0x400001000 + SPL_TOKEN_AMOUNT_OFF) = 0 := rfl
      rw [h0]; decide
    · exact VaultLedgerTrace.refl _

end LeanSVM.Verify
