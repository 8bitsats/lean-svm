/-
  LeanSVM.Verify.TypedAccounts
  Declarative Account Unpacking + Pure-Chain Transition Lifting (`check*`, `unpack1..unpack4`,
  `TxSlotBundle` lifters, and `svm_accounts` macro/elaborator).
  Strictly pure Lean 4 kernel proofs (`[propext, Classical.choice, Quot.sound]`).
-/
import Lean
import LeanSVM.Verify.TypedStruct

namespace LeanSVM.Verify

open LeanSVM

/-! ### 1. Zero-Overhead Runtime Slot Checks & `unpack1..unpack4` -/

@[inline] def checkSigner (acc : AccountView) (err : UInt64 := Err.missingRequiredSignature) : SolanaM Unit := AccountView.requireSigner acc err
@[inline] def checkWritable (acc : AccountView) (err : UInt64 := Err.invalidAccountData) : SolanaM Unit := AccountView.requireWritable acc err
@[inline] def checkOwned (acc : AccountView) (progId : Ptr) (exactLen : UInt64) : SolanaM Unit := do
  requireKeyEq (AccountView.ownerPtr acc) progId Err.illegalOwner; let dlen ← AccountView.dataLen acc; SolanaM.require (dlen == exactLen) Err.invalidAccountData
@[inline] def checkMagic (acc : AccountView) (magic : UInt32) : SolanaM Unit := do let m ← AccountView.readDataU32 acc 0; SolanaM.require (m == magic) Err.invalidAccountData
@[inline] def checkOwnedMagic (acc : AccountView) (progId : Ptr) (exactLen : UInt64) (magic : UInt32) : SolanaM Unit := do checkOwned acc progId exactLen; checkMagic acc magic
@[inline] def checkUninit (acc : AccountView) : SolanaM Unit := checkMagic acc 0
@[inline] def unpack1 (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData) := Input.parseStrict1 input dupErr
@[inline] def unpack2 (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData) := Input.parseStrict2 input dupErr
@[inline] def unpack3 (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData) := Input.parseStrict3 input dupErr
@[inline] def unpack4 (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData) := Input.parseStrict4 input dupErr
@[inline] def unpack5 (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData) := Input.parseStrict5 input dupErr
@[inline] def unpack6 (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData) := Input.parseStrict6 input dupErr
@[inline] def unpack7 (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData) := Input.parseStrict7 input dupErr
@[inline] def unpack8 (input : Ptr) (dupErr : UInt64 := Err.invalidAccountData) := Input.parseStrict8 input dupErr

/-! ### 2. `TxSlotBundle` Construction & 1-Call Slot-Check Lifters -/

def mkStrictBundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat}
    (hB : AgaveTxBounds c metas signers ix) (hLen : k ≤ metas.length)
    (hNd : ∀ i : Fin k, ((txAccSpecs c metas signers)[i.val]'(by rw [txAccSpecs_length]; exact Nat.lt_of_lt_of_le i.isLt hLen)).isDup = false) :
    TxSlotBundle c metas signers ix progId k := ⟨hB, hLen, fun _ => true, fun i _ => hNd i⟩

namespace TxSlotBundle
variable {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey} {k : Nat} (b : TxSlotBundle c metas signers ix progId k)

theorem lift_progId : readPubkey b.sPre b.progIdPtr = progId := serializeTx_progId_eq c metas signers ix progId b.hB
theorem lift_read_keyPtr {i : Fin k} (hnd : b.nonDup i = true) : readPubkey b.sPre (AccountView.keyPtr (b.slotPtr i.val)) = b.key i := (b.slot_info hnd).2.2.2.1
theorem lift_checkSigner {i : Fin k} (hnd : b.nonDup i = true) {err : UInt64} {s' : SvmState} (h : checkSigner (b.slotPtr i.val) err b.sPre = .ok () s') : b.key i ∈ signers ∧ s' = b.sPre := b.unpack_requireSigner_meta hnd h
theorem lift_checkWritable {i : Fin k} (hnd : b.nonDup i = true) {err : UInt64} {s' : SvmState} (h : checkWritable (b.slotPtr i.val) err b.sPre = .ok () s') : metaIsWritable metas (b.key i) = true ∧ s' = b.sPre := b.unpack_requireWritable_meta hnd h

theorem lift_checkOwned {i : Fin k} (hnd : b.nonDup i = true) {exactLen : UInt64}
    (hPos : 0 < exactLen.toNat) {s' : SvmState}
    (h : checkOwned (b.slotPtr i.val) b.progIdPtr exactLen b.sPre = .ok () s') :
    s' = b.sPre ∧ ∃ a : ChainAcct, c.accts (b.key i) = some a ∧
      a.owner = progId ∧ a.data.size = exactLen.toNat ∧ SpanValid (b.dataPtr i.val) exactLen := by
  unfold checkOwned AccountView.dataLen at h; rw [bind_ok_iff] at h
  rcases h with ⟨_, s1, hReq, hLenB⟩
  obtain ⟨hOwn, rfl⟩ := (requireKeyEq_ok_iff _ _ _ b.sPre s1).mp hReq
  simp only [bind_ok_iff, rawLoadU64_ok_iff, require_ok_iff, beq_iff_eq] at hLenB
  rcases hLenB with ⟨dlen, _, ⟨rfl, rfl⟩, hEqLen, rfl⟩
  have hI := b.slot_info hnd
  have hSzLt : (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hAcctOwn : (b.acct i).owner = progId := by rw [← hI.2.2.2.2.1, hOwn, b.lift_progId]
  have hAcctSz : (b.acct i).data.size = exactLen.toNat := by
    have hEq := congrArg UInt64.toNat (hI.2.2.2.2.2.2.1.symm.trans hEqLen)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hEq; exact hEq
  cases hGet : c.accts (b.key i) with
  | none => have h0 : (b.acct i).data.size = 0 := by unfold acct Chain.acctOrEmpty; rw [hGet]; rfl
            omega
  | some a =>
    have hOr : b.acct i = a := by unfold acct Chain.acctOrEmpty; rw [hGet]
    rw [hOr] at hAcctOwn hAcctSz
    exact ⟨rfl, a, rfl, hAcctOwn, hAcctSz, b.slot_dataSpanValid_of_eq hnd hEqLen⟩

theorem lift_checkMagic {i : Fin k} (hnd : b.nonDup i = true) {magic : UInt32}
    (hGe4 : 4 ≤ (b.acct i).data.size) {s' : SvmState}
    (h : checkMagic (b.slotPtr i.val) magic b.sPre = .ok () s') :
    s' = b.sPre ∧ byteArrayReadU32 (b.acct i).data 0 = magic := by
  unfold checkMagic AccountView.readDataU32 at h
  simp only [bind_ok_iff, rawLoadU32_ok_iff, require_ok_iff, beq_iff_eq] at h
  rcases h with ⟨m, _, ⟨rfl, rfl⟩, rfl, rfl⟩
  have hR32 := serializeTx_slot_readU32 c metas signers ix progId b.hB
    (Nat.lt_of_lt_of_le i.isLt b.hLen) (b.hNonDup i hnd) 0 hGe4
  rw [show (UInt64.ofNat 0) = 0 from rfl, u64_add_0] at hR32
  change b.sPre.readU32 (b.dataPtr i.val) = byteArrayReadU32 (b.acct i).data 0 at hR32
  exact ⟨rfl, by rw [← hR32]; exact congrArg b.sPre.readU32 (by dsimp [TxSlotBundle.dataPtr, AccountView.dataPtr]; rw [u64_add_0])⟩

theorem lift_checkOwnedMagic {i : Fin k} (hnd : b.nonDup i = true) {exactLen : UInt64}
    {magic : UInt32} (hGe4 : 4 ≤ exactLen.toNat) {s' : SvmState}
    (h : checkOwnedMagic (b.slotPtr i.val) b.progIdPtr exactLen magic b.sPre = .ok () s') :
    s' = b.sPre ∧ ∃ a : ChainAcct, c.accts (b.key i) = some a ∧
      a.owner = progId ∧ a.data.size = exactLen.toNat ∧ byteArrayReadU32 a.data 0 = magic ∧
      SpanValid (b.dataPtr i.val) exactLen := by
  unfold checkOwnedMagic at h; rw [bind_ok_iff] at h; rcases h with ⟨_, _, hOwn, hMag⟩
  obtain ⟨rfl, a, hGet, hO, hSz, hSv⟩ := b.lift_checkOwned hnd (by omega) hOwn
  have hOr : b.acct i = a := by unfold acct Chain.acctOrEmpty; rw [hGet]
  obtain ⟨rfl, hM⟩ := b.lift_checkMagic hnd (by rw [hOr, hSz]; exact hGe4) hMag
  rw [hOr] at hM; exact ⟨rfl, a, hGet, hO, hSz, hM, hSv⟩

theorem lift_disj_data {i j : Fin k} (hne : i ≠ j)
    (hndi : b.nonDup i = true) (hndj : b.nonDup j = true) {szI szJ : UInt64}
    (hI : szI.toNat ≤ (b.acct i).data.size) (hJ : szJ.toNat ≤ (b.acct j).data.size) :
    spansDisjoint (b.dataPtr i.val) szI (b.dataPtr j.val) szJ := by
  have hd := b.disj_data hne hndi hndj
  have hSzI : (b.acct i).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta i) (List.getElem_mem (Nat.lt_of_lt_of_le i.isLt b.hLen))
  have hSzJ : (b.acct j).data.size + ABI.accStrideRoundAdd.toNat < 2 ^ 64 :=
    b.hB.2.1 (b.accMeta j) (List.getElem_mem (Nat.lt_of_lt_of_le j.isLt b.hLen))
  have hR : ABI.accStrideRoundAdd.toNat = 10343 := rfl
  have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl
  have hL1 : szI.toNat ≤ (UInt64.ofNat (b.acct i).data.size + ABI.maxPermittedDataIncrease).toNat := by
    rw [u64_add_toNat_noWrap (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega),
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
  have hL2 : szJ.toNat ≤ (UInt64.ofNat (b.acct j).data.size + ABI.maxPermittedDataIncrease).toNat := by
    rw [u64_add_toNat_noWrap (by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega),
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]; omega
  unfold spansDisjoint at hd ⊢; rcases hd with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem data_disj_keyPtr {i j : Fin k} (hndi : b.nonDup i = true) (hndj : b.nonDup j = true)
    {off : UInt64} (hFit : off.toNat + 32 ≤ (b.acct i).data.size) :
    spansDisjoint (b.dataPtr i.val + off) 32 (AccountView.keyPtr (b.slotPtr j.val)) 32 ∧
    (AccountView.keyPtr (b.slotPtr j.val)).toNat + 32 ≤ 2 ^ 64 := by
  have hI := b.slot_info hndi; have hJ := b.slot_info hndj
  have hKI := keyPtr_toNat_of_lt (a := b.slotPtr j.val) (by omega)
  have hDI : (b.dataPtr i.val).toNat = (b.slotPtr i.val).toNat + 88 := dataPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have hDO : (b.dataPtr i.val + off).toNat = (b.dataPtr i.val).toNat + off.toNat := u64_add_toNat_noWrap (by omega)
  have h32 : (32 : UInt64).toNat = 32 := rfl
  refine ⟨?_, by omega⟩; unfold spansDisjoint; rw [hDO, hKI, h32]
  by_cases hEq : i = j
  · subst hEq; right; omega
  · rcases serializeTx_nonDup_disj_slots c metas signers ix progId b.hB
      (Nat.lt_of_lt_of_le i.isLt b.hLen) (Nat.lt_of_lt_of_le j.isLt b.hLen)
      (fun he => hEq (Fin.ext he)) (b.hNonDup i hndi) (b.hNonDup j hndj) with h | h
    · left; change (b.slotPtr i.val).toNat + 88 + (b.acct i).data.size + ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr j.val).toNat at h; omega
    · right; change (b.slotPtr j.val).toNat + 88 + (b.acct j).data.size + ABI.maxPermittedDataIncrease.toNat ≤ (b.slotPtr i.val).toNat at h; omega

theorem lift_requireKeyEq_data_key {i j : Fin k} (hndj : b.nonDup j = true)
    {off err : UInt64} {s' : SvmState}
    (h : requireKeyEq (b.dataPtr i.val + off) (AccountView.keyPtr (b.slotPtr j.val)) err b.sPre = .ok () s') :
    readPubkey b.sPre (b.dataPtr i.val + off) = b.key j ∧ s' = b.sPre := by
  rcases (requireKeyEq_ok_iff _ _ err b.sPre s').mp h with ⟨hEq, rfl⟩
  exact ⟨hEq.trans (b.lift_read_keyPtr hndj), rfl⟩

theorem keyPtr_spanValid {i : Fin k} (hnd : b.nonDup i = true) :
    SpanValid (AccountView.keyPtr (b.slotPtr i.val)) 32 := by
  have hI := b.slot_info hnd; have hS : STACK_MEM_HI.toNat ≤ ACC_MEM_LO.toNat := by decide
  have hKI := keyPtr_toNat_of_lt (a := b.slotPtr i.val) (by omega)
  have h32 : (32 : UInt64).toNat = 32 := rfl; exact ⟨by omega, by omega⟩

theorem inFieldSpan_sub_dirty {i : Fin k} (hnd : b.nonDup i = true) {dirty : List Nat} (hi : i.val ∈ dirty)
    {sz off len x : UInt64} (hSv : SpanValid (b.dataPtr i.val) sz) (hSz : sz.toNat ≤ (b.acct i).data.size)
    (hFit : off.toNat + len.toNat ≤ sz.toNat) (hx : inFieldSpans (b.dataPtr i.val) [⟨off, len⟩] x) :
    b.inDirtyDataSlots dirty x := by
  rcases hx with ⟨g, hg, hx⟩; cases List.mem_singleton.mp hg
  exact ⟨i, hi, hnd, by have hIn := hSv.inSpan_sub hFit hx; unfold inSpan at hIn; unfold inSpanNat; have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega⟩

theorem dirty_of_structWrites {s1 s2 : SvmState} {i : Fin k} (hnd : b.nonDup i = true) {dirty : List Nat}
    (hi : i.val ∈ dirty) {sz : UInt64} (hSv : SpanValid (b.dataPtr i.val) sz) (hSz : sz.toNat ≤ (b.acct i).data.size)
    {allowed : List FieldSpan} (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sz.toNat)
    (hW : StructMemWrites (b.dataPtr i.val) allowed s1 s2) : MemStackOr s1 s2 (b.inDirtyDataSlots dirty) :=
  MemStackOr.weaken (fun _ ⟨g, hg, hx⟩ => ⟨i, hi, hnd, by
    have hIn := hSv.inSpan_sub (hFit g hg) hx; unfold inSpan at hIn; unfold inSpanNat
    have hM : ABI.maxPermittedDataIncrease.toNat = 10240 := rfl; omega⟩) hW

theorem dirty_of_fieldWrite {s1 s2 : SvmState} {i : Fin k} (hnd : b.nonDup i = true) {dirty : List Nat}
    (hi : i.val ∈ dirty) {sz off len : UInt64} (hSv : SpanValid (b.dataPtr i.val) sz) (hSz : sz.toNat ≤ (b.acct i).data.size)
    (hFit : off.toNat + len.toNat ≤ sz.toNat) (hW : StructMemWrites (b.dataPtr i.val) [⟨off, len⟩] s1 s2) :
    MemStackOr s1 s2 (b.inDirtyDataSlots dirty) :=
  MemStackOr.weaken (fun _ => b.inFieldSpan_sub_dirty hnd hi hSv hSz hFit) hW

end TxSlotBundle

theorem spansDisjoint_sub_left {b1 l1 o1 w1 b2 l2 : UInt64} (hv : SpanValid b1 l1)
    (hfit : o1.toNat + w1.toNat ≤ l1.toNat) (hd : spansDisjoint b1 l1 b2 l2) :
    spansDisjoint (b1 + o1) w1 b2 l2 := by
  have ⟨hAdd, _, _⟩ := hv.field_noWrap hfit; unfold spansDisjoint at hd ⊢; rw [hAdd]
  rcases hd with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

theorem readPubkey_eq_of_memStackOr_span {s1 s2 : SvmState} {pk base sz : Ptr}
    (hvPk : SpanValid pk 32) (hDisj : spansDisjoint pk 32 base sz)
    (hMem : MemStackOr s1 s2 (inSpan base sz)) : readPubkey s2 pk = readPubkey s1 pk := by
  have h := hMem.readPubkey_outside hvPk (off := 0) (by decide)
    (fun _ hx => not_inSpan_of_spansDisjoint (spansDisjoint_symm hDisj) (by rwa [u64_add_0] at hx))
  rwa [u64_add_0] at h

theorem readPubkey_eq_of_structWrites_disj {s1 s2 : SvmState} {pk base sz : Ptr}
    {allowed : List FieldSpan} (hvPk : SpanValid pk 32) (hv : SpanValid base sz)
    (hFit : ∀ g ∈ allowed, g.off.toNat + g.size.toNat ≤ sz.toNat) (hDisj : spansDisjoint pk 32 base sz)
    (hW : StructMemWrites base allowed s1 s2) : readPubkey s2 pk = readPubkey s1 pk := by
  have h := (accUnch_of_structWrites_disj hvPk hv hFit hDisj hW).readPubkey hvPk (off := 0) (by decide)
  rw [u64_add_0] at h; exact h.symm

/-! ### 3. `unpack1..unpack4` Bundle Lifters -/

private theorem nonDup_of_specs {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey}
    {ix : ByteArray} {progId : Pubkey} (hB : AgaveTxBounds c metas signers ix) {k : Nat}
    (hk : k ≤ (txAccSpecs c metas signers).length)
    (hAll : ∀ j : Nat, (hj : j < k) → ((txAccSpecs c metas signers)[j]'(by
      rw [txAccSpecs_length] at hk ⊢; exact Nat.lt_of_lt_of_le hj hk)).isDup = false) :
    ∃ b : TxSlotBundle c metas signers ix progId k, (∀ i, b.nonDup i = true) :=
  ⟨mkStrictBundle hB (by rw [txAccSpecs_length] at hk; exact hk) (fun i => hAll i.val i.isLt), fun _ => rfl⟩

theorem unpack1_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {dupErr : UInt64} {a0 : AccountView} {ixS : ByteSlice} {pid : Ptr} {s' : SvmState}
    (h : unpack1 ACC_MEM_LO dupErr (serializeTx c metas signers ix progId) = .ok (a0, ixS, pid) s') :
    s' = serializeTx c metas signers ix progId ∧ ∃ b : TxSlotBundle c metas signers ix progId 1, (∀ i, b.nonDup i = true) ∧
      a0 = b.slotPtr 0 ∧ ixS = { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } ∧ pid = b.progIdPtr := by
  obtain ⟨rfl, hL, rfl, rfl, rfl, m0⟩ := (serializeTx_valid_input_of_bounds c metas signers ix progId hB).parseStrict1_ok h
  have ⟨b, hnd⟩ := nonDup_of_specs (progId := progId) hB hL (fun | 0, _ => m0); exact ⟨rfl, b, hnd, rfl, rfl, rfl⟩

theorem unpack2_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {dupErr : UInt64} {a0 a1 : AccountView} {ixS : ByteSlice} {pid : Ptr} {s' : SvmState}
    (h : unpack2 ACC_MEM_LO dupErr (serializeTx c metas signers ix progId) = .ok (a0, a1, ixS, pid) s') :
    s' = serializeTx c metas signers ix progId ∧ ∃ b : TxSlotBundle c metas signers ix progId 2, (∀ i, b.nonDup i = true) ∧
      a0 = b.slotPtr 0 ∧ a1 = b.slotPtr 1 ∧ ixS = { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } ∧ pid = b.progIdPtr := by
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, m0, m1⟩ := (serializeTx_valid_input_of_bounds c metas signers ix progId hB).parseStrict2_ok h
  have ⟨b, hnd⟩ := nonDup_of_specs (progId := progId) hB hL (fun | 0, _ => m0 | 1, _ => m1); exact ⟨rfl, b, hnd, rfl, rfl, rfl, rfl⟩

theorem unpack3_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {dupErr : UInt64} {a0 a1 a2 : AccountView} {ixS : ByteSlice} {pid : Ptr} {s' : SvmState}
    (h : unpack3 ACC_MEM_LO dupErr (serializeTx c metas signers ix progId) = .ok (a0, a1, a2, ixS, pid) s') :
    s' = serializeTx c metas signers ix progId ∧ ∃ b : TxSlotBundle c metas signers ix progId 3, (∀ i, b.nonDup i = true) ∧
      a0 = b.slotPtr 0 ∧ a1 = b.slotPtr 1 ∧ a2 = b.slotPtr 2 ∧ ixS = { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } ∧ pid = b.progIdPtr := by
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl, m0, m1, m2⟩ := (serializeTx_valid_input_of_bounds c metas signers ix progId hB).parseStrict3_ok h
  have ⟨b, hnd⟩ := nonDup_of_specs (progId := progId) hB hL (fun | 0, _ => m0 | 1, _ => m1 | 2, _ => m2); exact ⟨rfl, b, hnd, rfl, rfl, rfl, rfl, rfl⟩

theorem unpack4_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {dupErr : UInt64} {a0 a1 a2 a3 : AccountView} {ixS : ByteSlice} {pid : Ptr} {s' : SvmState}
    (h : unpack4 ACC_MEM_LO dupErr (serializeTx c metas signers ix progId) = .ok (a0, a1, a2, a3, ixS, pid) s') :
    s' = serializeTx c metas signers ix progId ∧ ∃ b : TxSlotBundle c metas signers ix progId 4, (∀ i, b.nonDup i = true) ∧
      a0 = b.slotPtr 0 ∧ a1 = b.slotPtr 1 ∧ a2 = b.slotPtr 2 ∧ a3 = b.slotPtr 3 ∧ ixS = { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } ∧ pid = b.progIdPtr := by
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl, rfl, m0, m1, m2, m3⟩ := (serializeTx_valid_input_of_bounds c metas signers ix progId hB).parseStrict4_ok h
  have ⟨b, hnd⟩ := nonDup_of_specs (progId := progId) hB hL (fun | 0, _ => m0 | 1, _ => m1 | 2, _ => m2 | 3, _ => m3); exact ⟨rfl, b, hnd, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem unpack5_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {dupErr : UInt64} {a0 a1 a2 a3 a4 : AccountView} {ixS : ByteSlice} {pid : Ptr} {s' : SvmState}
    (h : unpack5 ACC_MEM_LO dupErr (serializeTx c metas signers ix progId) = .ok (a0, a1, a2, a3, a4, ixS, pid) s') :
    s' = serializeTx c metas signers ix progId ∧ ∃ b : TxSlotBundle c metas signers ix progId 5, (∀ i, b.nonDup i = true) ∧
      a0 = b.slotPtr 0 ∧ a1 = b.slotPtr 1 ∧ a2 = b.slotPtr 2 ∧ a3 = b.slotPtr 3 ∧ a4 = b.slotPtr 4 ∧ ixS = { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } ∧ pid = b.progIdPtr := by
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, m0, m1, m2, m3, m4⟩ := (serializeTx_valid_input_of_bounds c metas signers ix progId hB).parseStrict5_ok h
  have ⟨b, hnd⟩ := nonDup_of_specs (progId := progId) hB hL (fun | 0, _ => m0 | 1, _ => m1 | 2, _ => m2 | 3, _ => m3 | 4, _ => m4); exact ⟨rfl, b, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem unpack6_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {dupErr : UInt64} {a0 a1 a2 a3 a4 a5 : AccountView} {ixS : ByteSlice} {pid : Ptr} {s' : SvmState}
    (h : unpack6 ACC_MEM_LO dupErr (serializeTx c metas signers ix progId) = .ok (a0, a1, a2, a3, a4, a5, ixS, pid) s') :
    s' = serializeTx c metas signers ix progId ∧ ∃ b : TxSlotBundle c metas signers ix progId 6, (∀ i, b.nonDup i = true) ∧
      a0 = b.slotPtr 0 ∧ a1 = b.slotPtr 1 ∧ a2 = b.slotPtr 2 ∧ a3 = b.slotPtr 3 ∧ a4 = b.slotPtr 4 ∧ a5 = b.slotPtr 5 ∧ ixS = { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } ∧ pid = b.progIdPtr := by
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, m0, m1, m2, m3, m4, m5⟩ := (serializeTx_valid_input_of_bounds c metas signers ix progId hB).parseStrict6_ok h
  have ⟨b, hnd⟩ := nonDup_of_specs (progId := progId) hB hL (fun | 0, _ => m0 | 1, _ => m1 | 2, _ => m2 | 3, _ => m3 | 4, _ => m4 | 5, _ => m5); exact ⟨rfl, b, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem unpack7_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {dupErr : UInt64} {a0 a1 a2 a3 a4 a5 a6 : AccountView} {ixS : ByteSlice} {pid : Ptr} {s' : SvmState}
    (h : unpack7 ACC_MEM_LO dupErr (serializeTx c metas signers ix progId) = .ok (a0, a1, a2, a3, a4, a5, a6, ixS, pid) s') :
    s' = serializeTx c metas signers ix progId ∧ ∃ b : TxSlotBundle c metas signers ix progId 7, (∀ i, b.nonDup i = true) ∧
      a0 = b.slotPtr 0 ∧ a1 = b.slotPtr 1 ∧ a2 = b.slotPtr 2 ∧ a3 = b.slotPtr 3 ∧ a4 = b.slotPtr 4 ∧ a5 = b.slotPtr 5 ∧ a6 = b.slotPtr 6 ∧ ixS = { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } ∧ pid = b.progIdPtr := by
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, m0, m1, m2, m3, m4, m5, m6⟩ := (serializeTx_valid_input_of_bounds c metas signers ix progId hB).parseStrict7_ok h
  have ⟨b, hnd⟩ := nonDup_of_specs (progId := progId) hB hL (fun | 0, _ => m0 | 1, _ => m1 | 2, _ => m2 | 3, _ => m3 | 4, _ => m4 | 5, _ => m5 | 6, _ => m6); exact ⟨rfl, b, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem unpack8_bundle {c : Chain} {metas : List TxAccMeta} {signers : List Pubkey} {ix : ByteArray} {progId : Pubkey}
    (hB : AgaveTxBounds c metas signers ix) {dupErr : UInt64} {a0 a1 a2 a3 a4 a5 a6 a7 : AccountView} {ixS : ByteSlice} {pid : Ptr} {s' : SvmState}
    (h : unpack8 ACC_MEM_LO dupErr (serializeTx c metas signers ix progId) = .ok (a0, a1, a2, a3, a4, a5, a6, a7, ixS, pid) s') :
    s' = serializeTx c metas signers ix progId ∧ ∃ b : TxSlotBundle c metas signers ix progId 8, (∀ i, b.nonDup i = true) ∧
      a0 = b.slotPtr 0 ∧ a1 = b.slotPtr 1 ∧ a2 = b.slotPtr 2 ∧ a3 = b.slotPtr 3 ∧ a4 = b.slotPtr 4 ∧ a5 = b.slotPtr 5 ∧ a6 = b.slotPtr 6 ∧ a7 = b.slotPtr 7 ∧ ixS = { ptr := afterAccsPtr ACC_MEM_LO b.specs + 8, len := UInt64.ofNat ix.size } ∧ pid = b.progIdPtr := by
  obtain ⟨rfl, hL, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, m0, m1, m2, m3, m4, m5, m6, m7⟩ := (serializeTx_valid_input_of_bounds c metas signers ix progId hB).parseStrict8_ok h
  have ⟨b, hnd⟩ := nonDup_of_specs (progId := progId) hB hL (fun | 0, _ => m0 | 1, _ => m1 | 2, _ => m2 | 3, _ => m3 | 4, _ => m4 | 5, _ => m5 | 6, _ => m6 | 7, _ => m7); exact ⟨rfl, b, hnd, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 4. Declarative `svm_accounts` Macro & Elaborator -/

syntax svmSlotAttr := ident (colGt term:arg)?
syntax svmSlotDecl := optional("|") ident ":" sepBy1(svmSlotAttr, ",")
syntax (name := svmAccountsCmd) (docComment)? "svm_accounts " ident " where " (colGt svmSlotDecl)+ : command

section Meta
open Lean Elab Command

private structure SlotSpec where
  name : Name
  isSigner : Bool := false
  isWrt : Bool := false
  ownedSz? : Option Term := none
  magic? : Option Term := none
  deriving Inhabited
private def mkAP (s : String) : Ident := mkIdent (Name.mkSimple s)
private def mkAF (f : Name) (sfx : String) : Ident := mkAP (f.toString ++ sfx)
private def parseSlotAttrs (attrs : Array Syntax) : CommandElabM (Bool × Bool × Option Term × Option Term) := do
  let mut sg := false; let mut wr := false; let mut own : Option Term := none; let mut mag : Option Term := none
  for a in attrs do
    match a[0].getId.toString with
    | "readonly" | "readOnly" | "any" => pure () | "signer" => sg := true | "writable" => wr := true
    | "owned" => if a[1].isNone then throwErrorAt a "`owned` needs size" else own := some ⟨a[1][0]⟩
    | "magic" => if a[1].isNone then throwErrorAt a "`magic` needs magic" else mag := some ⟨a[1][0]⟩
    | "uninit" => mag := some (Syntax.mkNumLit "0") | s => throwErrorAt a s!"unknown attribute `{s}`"
  if mag.isSome && own.isNone then throwError "`magic`/`uninit` requires `owned <size>`"
  pure (sg, wr, own, mag)
private def mkTupleL : List Ident → CommandElabM Term | [] => `(Unit) | [x] => pure (x : Term) | x :: xs => do `(($x, $(← mkTupleL xs)))
private def mkTuplePat : List Ident → CommandElabM (TSyntax `rcasesPat) | [] => `(rcasesPat| _) | [x] => `(rcasesPat| $x:ident) | x :: xs => do `(rcasesPat| ⟨$x:ident, $(← mkTuplePat xs)⟩)
private def mkRflPat : Nat → CommandElabM (TSyntax `rcasesPat)
  | 0 | 1 => `(rcasesPat| $(mkAP "rfl"):ident)
  | n + 1 => do `(rcasesPat| ⟨$(mkAP "rfl"):ident, $(← mkRflPat n)⟩)

@[command_elab svmAccountsCmd] def elabSvmAccounts : CommandElab := fun stx => do
  let accsId : Ident := ⟨stx[2]⟩; let decls := stx[4].getArgs; let k := decls.size
  if k == 0 || k > 8 then throwErrorAt stx s!"svm_accounts supports 1..8 slots (got {k})"
  let slots ← decls.mapM fun d => do let (sg, wr, own, mag) ← parseSlotAttrs d[3].getSepArgs; pure ({ name := d[1].getId, isSigner := sg, isWrt := wr, ownedSz? := own, magic? := mag } : SlotSpec)
  let aIds := (Array.range k).map fun i => mkAP s!"a{i}"; let ixId := mkAP "ixS"; let pidId := mkAP "pid"; let inId := mkAP "input"
  let pat ← mkTupleL (aIds.toList ++ [ixId, pidId]); let mut retTy ← `(LeanSVM.ByteSlice × LeanSVM.Ptr)
  for _ in [0:k] do retTy ← `(LeanSVM.AccountView × $retTy)
  let mut chkStmts : Array (TSyntax `Lean.Parser.Term.doSeqItem) := #[← `(Lean.Parser.Term.doSeqItem| let $pat:term ← ($(mkIdent (`LeanSVM.Verify ++ Name.mkSimple s!"unpack{k}")) $inId))]
  for idx in [0:k] do
    let sp := slots[idx]!; let ai := aIds[idx]!
    if sp.isSigner then chkStmts := chkStmts.push (← `(Lean.Parser.Term.doSeqItem| LeanSVM.Verify.checkSigner $ai))
    if sp.isWrt then chkStmts := chkStmts.push (← `(Lean.Parser.Term.doSeqItem| LeanSVM.Verify.checkWritable $ai))
    match sp.ownedSz?, sp.magic? with
    | some sz, some mg => chkStmts := chkStmts.push (← `(Lean.Parser.Term.doSeqItem| LeanSVM.Verify.checkOwnedMagic $ai $pidId $sz $mg))
    | some sz, none => chkStmts := chkStmts.push (← `(Lean.Parser.Term.doSeqItem| LeanSVM.Verify.checkOwned $ai $pidId $sz))
    | _, _ => pure ()
  chkStmts := chkStmts.push (← `(Lean.Parser.Term.doSeqItem| return $pat)); elabCommand (← `(command| namespace $accsId))
  let unpackId := mkAP "unpack"; let bundleId := mkAP "Bundle"; let kLit : Term := Syntax.mkNumLit (toString k)
  elabCommand (← `(command| @[inline] def $unpackId ($inId : LeanSVM.Ptr) : LeanSVM.SolanaM $retTy := do $[$chkStmts]*))
  let cId := mkAP "c"; let mId := mkAP "metas"; let sgId := mkAP "signers"; let ixArgId := mkAP "ix"; let progId := mkAP "progId"; let txId := mkAP "tx"; let ndId := mkAP "allNonDup"
  let mkSB := fun (nm : Ident) (ty : Term) => `(Lean.Parser.Command.structSimpleBinder| $nm:ident : $ty)
  let mut bFields := #[← mkSB txId (← `(LeanSVM.Verify.TxSlotBundle $cId $mId $sgId $ixArgId $progId $kLit)), ← mkSB ndId (← `(∀ i : Fin $kLit, LeanSVM.Verify.TxSlotBundle.nonDup $txId i = true))]
  for idx in [0:k] do
    let sp := slots[idx]!; let iLit : Term := Syntax.mkNumLit (toString idx); let finT ← `(⟨$iLit, by decide⟩)
    if sp.isSigner then bFields := bFields.push (← mkSB (mkAF sp.name "_signer") (← `(LeanSVM.Verify.TxSlotBundle.key $txId $finT ∈ $sgId)))
    if sp.isWrt then bFields := bFields.push (← mkSB (mkAF sp.name "_writable") (← `(LeanSVM.Verify.metaIsWritable $mId (LeanSVM.Verify.TxSlotBundle.key $txId $finT) = true)))
    if let some sz := sp.ownedSz? then
      let ac := mkAF sp.name "Acct"
      bFields := bFields ++ #[← mkSB ac (← `(LeanSVM.Verify.ChainAcct)), ← mkSB (mkAF sp.name "_some") (← `(($cId).accts (LeanSVM.Verify.TxSlotBundle.key $txId $finT) = some $ac)), ← mkSB (mkAF sp.name "_owner") (← `(LeanSVM.Verify.ChainAcct.owner $ac = $progId)), ← mkSB (mkAF sp.name "_size") (← `((LeanSVM.Verify.ChainAcct.data $ac).size = ($sz).toNat)), ← mkSB (mkAF sp.name "_spanValid") (← `(LeanSVM.Verify.SpanValid (LeanSVM.Verify.TxSlotBundle.dataPtr $txId $iLit) $sz))]
      if let some mg := sp.magic? then bFields := bFields.push (← mkSB (mkAF sp.name "_magic") (← `(LeanSVM.Verify.byteArrayReadU32 (LeanSVM.Verify.ChainAcct.data $ac) 0 = $mg)))
  elabCommand (← `(command| structure $bundleId ($cId : LeanSVM.Verify.Chain) ($mId : List LeanSVM.Verify.TxAccMeta) ($sgId : List LeanSVM.Verify.Pubkey) ($ixArgId : ByteArray) ($progId : LeanSVM.Verify.Pubkey) where $[$bFields]*))
  elabCommand (← `(command| namespace $bundleId)); let uId := mkAP "u"
  for idx in [0:k] do
    let sp := slots[idx]!; let iLit : Term := Syntax.mkNumLit (toString idx)
    elabCommand (← `(command| def $(mkAF sp.name "Ptr") {c m sg ix p} ($uId : $bundleId c m sg ix p) : LeanSVM.Ptr := ($uId).tx.slotPtr $iLit))
    elabCommand (← `(command| def $(mkAF sp.name "Data") {c m sg ix p} ($uId : $bundleId c m sg ix p) : LeanSVM.Ptr := ($uId).tx.dataPtr $iLit))
    elabCommand (← `(command| def $(mkAF sp.name "Key") {c m sg ix p} ($uId : $bundleId c m sg ix p) : LeanSVM.Verify.Pubkey := ($uId).tx.key ⟨$iLit, by decide⟩))
  elabCommand (← `(command| theorem $(mkAP "disj_data") {c m sg ix p} ($uId : $bundleId c m sg ix p) {$(mkAP "i") $(mkAP "j") : Fin $kLit} (hne : $(mkAP "i") ≠ $(mkAP "j")) {$(mkAP "szI") $(mkAP "szJ") : UInt64} (hI : ($(mkAP "szI")).toNat ≤ (($uId).tx.acct $(mkAP "i")).data.size) (hJ : ($(mkAP "szJ")).toNat ≤ (($uId).tx.acct $(mkAP "j")).data.size) : LeanSVM.Verify.spansDisjoint (($uId).tx.dataPtr ($(mkAP "i")).val) $(mkAP "szI") (($uId).tx.dataPtr ($(mkAP "j")).val) $(mkAP "szJ") := ($uId).tx.lift_disj_data hne (($uId).allNonDup $(mkAP "i")) (($uId).allNonDup $(mkAP "j")) hI hJ))
  elabCommand (← `(command| theorem $(mkAP "commit_untouched") {c m sg ix p} ($uId : $bundleId c m sg ix p) {s0 sPost : LeanSVM.SvmState} (hs0 : s0.mem = ($uId).tx.sPre.mem) {dirty : List Nat} (hFrame : LeanSVM.Verify.MemStackOr s0 sPost (($uId).tx.inDirtyDataSlots dirty)) {key : LeanSVM.Verify.Pubkey} (hNotDirty : ∀ i : Fin $kLit, ($uId).tx.key i = key → i.val ∉ dirty) (hNotNew : c.accts key = none → LeanSVM.Verify.metaIsWritable m key = false) : (LeanSVM.Verify.commitTx c m sg sPost).accts key = c.accts key := ($uId).tx.commitTx_untouched_of_memStackOr hs0 (hFrame.weaken fun _ => ($uId).tx.inDirtyDataSlots_sub_inDirtySlots) (fun i _ => hNotDirty i) hNotNew))
  elabCommand (← `(command| end $bundleId))
  let hBId := mkAP "hB"; let hId := mkAP "h"; let s'Id := mkAP "s'"; let bId := mkAP "b"; let hndId := mkAP "hnd"; let hRestId := mkAP "hRest"
  let eqTerms ← (Array.range k).mapM fun idx => do let ai : Ident := aIds[idx]!; `($ai = ($uId).tx.slotPtr $(Syntax.mkNumLit (toString idx)))
  let eqConj ← eqTerms.foldrM (init := ← `($ixId = { ptr := LeanSVM.Verify.afterAccsPtr LeanSVM.ACC_MEM_LO ($uId).tx.specs + 8, len := UInt64.ofNat ($ixArgId).size } ∧ $pidId = ($uId).tx.progIdPtr)) fun e acc => `($e ∧ $acc)
  let bPat ← mkTuplePat ((Array.range (k + 2)).map fun i => mkAP s!"r{i}").toList
  let rflId := mkAP "rfl"
  let mut obtPat ← `(rcasesPat| $rflId:ident)
  for _ in [0 : k + 1] do obtPat ← `(rcasesPat| ⟨$rflId:ident, $obtPat⟩)
  obtPat ← `(rcasesPat| ⟨$rflId:ident, ⟨$bId:ident, ⟨$hndId:ident, $obtPat⟩⟩⟩)
  let unpackLft := mkIdent (`LeanSVM.Verify ++ Name.mkSimple s!"unpack{k}_bundle")
  let introTerms : Array Term := (aIds ++ #[ixId, pidId, s'Id, hId]).map fun (i : Ident) => (i : Term)
  let mut peelTacs : Array (TSyntax `tactic) := #[
    ← `(tactic| intro $[$introTerms]*), ← `(tactic| unfold $unpackId at $hId:ident),
    ← `(tactic| obtain ⟨$bPat, _, hParse, $hRestId:ident⟩ := (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp $hId),
    ← `(tactic| obtain $obtPat := $unpackLft $hBId hParse), ← `(tactic| dsimp only at $hRestId:ident)]
  let mut bArgs : Array Term := #[]
  for idx in [0:k] do
    let sp := slots[idx]!; let iLit : Term := Syntax.mkNumLit (toString idx)
    let step ← `(tactic| obtain ⟨_, _, hChk, $hRestId:ident⟩ := (LeanSVM.Verify.bind_ok_iff _ _ _ _ _).mp $hRestId)
    if sp.isSigner then let hSg := mkAP s!"hSg{idx}"; bArgs := bArgs.push hSg; peelTacs := peelTacs ++ #[step, ← `(tactic| obtain ⟨$hSg, $rflId:ident⟩ := ($bId).lift_checkSigner ($hndId ⟨$iLit, by decide⟩) hChk)]
    if sp.isWrt then let hWr := mkAP s!"hWr{idx}"; bArgs := bArgs.push hWr; peelTacs := peelTacs ++ #[step, ← `(tactic| obtain ⟨$hWr, $rflId:ident⟩ := ($bId).lift_checkWritable ($hndId ⟨$iLit, by decide⟩) hChk)]
    if let some sz := sp.ownedSz? then
      let ac := mkAP s!"ac{idx}"; let hs := mkAP s!"hSo{idx}"; let ho := mkAP s!"hOw{idx}"; let hsz := mkAP s!"hSz{idx}"; let hsv := mkAP s!"hSv{idx}"
      if sp.magic?.isSome then
        let hmg := mkAP s!"hMg{idx}"; bArgs := bArgs ++ #[ac, hs, ho, hsz, hsv, hmg]
        peelTacs := peelTacs ++ #[step, ← `(tactic| obtain ⟨$rflId:ident, $ac, $hs, $ho, $hsz, $hmg, $hsv⟩ := ($bId).lift_checkOwnedMagic (exactLen := $sz) ($hndId ⟨$iLit, by decide⟩) (by decide) hChk)]
      else
        bArgs := bArgs ++ #[ac, hs, ho, hsz, hsv]
        peelTacs := peelTacs ++ #[step, ← `(tactic| obtain ⟨$rflId:ident, $ac, $hs, $ho, $hsz, $hsv⟩ := ($bId).lift_checkOwned (exactLen := $sz) ($hndId ⟨$iLit, by decide⟩) (by decide) hChk)]
  let tupPat ← mkRflPat (k + 2); let rfls := Array.replicate (k + 2) (← `(rfl))
  peelTacs := peelTacs ++ #[
    ← `(tactic| obtain ⟨hTup, $rflId:ident⟩ := (LeanSVM.Verify.pure_ok_iff _ _ _ _).mp $hRestId),
    ← `(tactic| rcases hTup with $tupPat), ← `(tactic| exact ⟨rfl, ⟨$bId, $hndId, $[$bArgs],*⟩, $[$rfls],*⟩)]
  let mut thmTy ← `(∀ {$ixId : LeanSVM.ByteSlice} {$pidId : LeanSVM.Ptr} {$s'Id : LeanSVM.SvmState},
    $unpackId LeanSVM.ACC_MEM_LO (LeanSVM.Verify.serializeTx $cId $mId $sgId $ixArgId $progId) = .ok $pat $s'Id →
    $s'Id = LeanSVM.Verify.serializeTx $cId $mId $sgId $ixArgId $progId ∧ ∃ $uId:ident : $bundleId $cId $mId $sgId $ixArgId $progId, $eqConj)
  for id in aIds.reverse do thmTy ← `(∀ {$id : LeanSVM.AccountView}, $thmTy)
  elabCommand (← `(command| theorem $(mkAP "unpack_sound") {$cId : LeanSVM.Verify.Chain}
      {$mId : List LeanSVM.Verify.TxAccMeta} {$sgId : List LeanSVM.Verify.Pubkey} {$ixArgId : ByteArray} {$progId : LeanSVM.Verify.Pubkey}
      ($hBId : LeanSVM.Verify.AgaveTxBounds $cId $mId $sgId $ixArgId) : $thmTy := by $[$peelTacs]*))
  elabCommand (← `(command| end $accsId))

end Meta
end LeanSVM.Verify
