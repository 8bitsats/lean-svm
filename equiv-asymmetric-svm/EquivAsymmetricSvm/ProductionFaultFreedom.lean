/-
  EquivAsymmetricSvm.ProductionFaultFreedom
  EXPLICIT NON-PARTIAL FAULT-FREEDOM DIRECTLY ON THE SHIPPED 1,160-BYTE ELF (`prodElfBytes`):

  Eliminates `.stuck => True` AND eliminates `ProgramLoadedFull` completely!
  Working directly on `prodProgram` (loaded from the actual 1,160-byte `Examples.CertifiedCounter`
  ELF via `Svm.Elf.load prodElfBytes`, with `Svm.verify prodProgram = .ok ()`), proves for ANY
  `Svm.SyscallHandler σ`, ANY flat 1-account input buffer `buf` (`10392 + ixLen ≤ buf.size ≤ 2^32`),
  ANY counter value `cur`, ANY `delta`, and ANY 32-byte `progId`:

  1. `prod_elf_fault_free_increment` (`cu ≥ 49`):
     - `∀ flt sF eF, Svm.run prodProgram h s0 env ≠ .fault flt sF eF`
     - `∀ g sG eG, Svm.run prodProgram h s0 env ≠ .gap g sG eG`
     - `∃ s', Svm.run prodProgram h s0 env = .exit s' env`
     - `s'.cu = cu - 49`
     - `Svm.Conformance.observe prodProgram h s0 env = { status := .ok, r0 := 0, cu := cu - 49 }`
     - `s'.mem.input = Svm.FlatInput.regions (Svm.storeLE buf 96 (cur + 1).toNat 8)`
     - `Svm.loadLE64 (Svm.storeLE buf 96 (cur + 1).toNat 8) 96 8 = cur + 1`
  2. `prod_elf_fault_free_add` (`cu ≥ 51`):
     - Exact same non-partial fault-freedom & `Svm.Conformance.observe` for `op = 2` (Add `delta`),
       updating the 8-byte counter from `cur` to `cur + delta` in exactly 51 CU!
  3. `prod_elf_fault_free_reject_no_accounts` (`cu ≥ 4`):
     - Exact non-partial fault-freedom on the rejection path (`numAccounts = 0`), exiting cleanly
       with `r0 = 47244640256` (`NotEnoughAccountKeys`) in 4 CU with `s'.mem = m0.mem`!

  Pure kernel Lean: 0 `sorry`, strictly `[propext, Classical.choice, Quot.sound]` ONLY.
-/
import EquivAsymmetricSvm.ProductionEndToEnd

namespace EquivAsymmetricSvm

open EquivAsymmetricSvm.ProductionArtifact

/-! ### 1. Opaque-State Forward-Stepping Combinators on `prodProgram` (Zero `.stuck => True`!) -/

private theorem svm_run_step_next {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (m m' : Svm.Machine) (cu : Nat) (env : σ)
    (hStep : Svm.step p { toMachine := m, cu := cu + 1 } = .next { toMachine := m', cu := cu }) :
    Svm.run p h { toMachine := m, cu := cu + 1 } env =
      Svm.run p h { toMachine := m', cu := cu } env := by
  unfold Svm.run
  conv => lhs; unfold Svm.runFuel
  rw [hStep]

private theorem svm_run_step_exit {σ : Type} (p : Svm.Program) (h : Svm.SyscallHandler σ)
    (m : Svm.Machine) (cu : Nat) (env : σ)
    (hStep : Svm.step p { toMachine := m, cu := cu + 1 } = .exit { toMachine := m, cu := cu }) :
    Svm.run p h { toMachine := m, cu := cu + 1 } env =
      .exit { toMachine := m, cu := cu } env := by
  unfold Svm.run
  conv => lhs; unfold Svm.runFuel
  rw [hStep]

private theorem u64_add_off_eq (k off : Nat) (hOff15 : off < 2 ^ 15) (hk : k + off < 2 ^ 32) :
    Svm.inputRegionStart + UInt64.ofNat k + Svm.sx16 (UInt16.ofNat off) =
      Svm.inputRegionStart + UInt64.ofNat (k + off) := by
  have hSx : Svm.sx16 (UInt16.ofNat off) = UInt64.ofNat off := by
    apply UInt64.toNat_inj.mp
    unfold Svm.sx16
    have hToInt : (BitVec.ofNat 16 off).toInt = (off : Int) := by
      rw [BitVec.toInt_eq_toNat_cond]
      simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 16)]
      omega
    have hExtInt : (BitVec.signExtend 64 (BitVec.ofNat 16 off)).toInt = (off : Int) := by
      rw [BitVec.toInt_signExtend_of_le (by decide), hToInt]
    have hCond := BitVec.toInt_eq_toNat_cond (BitVec.signExtend 64 (BitVec.ofNat 16 off))
    rw [hExtInt] at hCond
    have hLt := (BitVec.signExtend 64 (BitVec.ofNat 16 off)).isLt
    change (BitVec.signExtend 64 (BitVec.ofNat 16 off)).toNat = (UInt64.ofNat off).toNat
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    omega
  rw [hSx]
  apply UInt64.toNat_inj.mp
  have hI : Svm.inputRegionStart.toNat = 0x400000000 := by decide
  simp only [UInt64.toNat_add, hI, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k + off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 0x400000000 + k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 0x400000000 + k + off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 0x400000000 + (k + off) < 2 ^ 64)]
  omega

private theorem u64_add_u64_input (k x : Nat) (hk : k + x < 2 ^ 32) :
    Svm.inputRegionStart + UInt64.ofNat k + UInt64.ofNat x =
      Svm.inputRegionStart + UInt64.ofNat (k + x) := by
  apply UInt64.toNat_inj.mp
  have hI : Svm.inputRegionStart.toNat = 0x400000000 := by decide
  simp only [UInt64.toNat_add, hI, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : x < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : k + x < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 0x400000000 + k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 0x400000000 + k + x < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 0x400000000 + (k + x) < 2 ^ 64)]
  omega

private theorem sx32_10343 : Svm.sx32 (10343 : UInt32) = UInt64.ofNat 10343 := by decide
private theorem sx32_m8 : Svm.sx32 (4294967288 : UInt32) = (0xFFFFFFFFFFFFFFF8 : UInt64) := by decide
private theorem sx32_m1 : Svm.sx32 (4294967295 : UInt32) = (0xFFFFFFFFFFFFFFFF : UInt64) := by decide
private theorem sx32_8 : Svm.sx32 (8 : UInt32) = UInt64.ofNat 8 := by decide
private theorem sx32_1 : Svm.sx32 (1 : UInt32) = 1 := by decide
private theorem sx32_0 : Svm.sx32 (0 : UInt32) = 0 := by decide
private theorem sx32_2 : Svm.sx32 (2 : UInt32) = 2 := by decide
private theorem sx32_9 : Svm.sx32 (9 : UInt32) = 9 := by decide
private theorem sx32_255 : Svm.sx32 (255 : UInt32) = 255 := by decide

private theorem aligned_8_eq :
    ((8 : UInt64) + UInt64.ofNat 10343) &&& (0xFFFFFFFFFFFFFFF8 : UInt64) = UInt64.ofNat 10344 := by
  decide

private theorem one_add_m1 : (1 : UInt64) + (0xFFFFFFFFFFFFFFFF : UInt64) = 0 := by decide

private theorem getReg_setReg_self (m : Svm.Machine) (r : Svm.Reg) (v : UInt64) :
    (m.setReg r v).getReg r = v := by
  simp [Svm.Machine.setReg, Svm.Machine.getReg]

private theorem getReg_setReg_ne (m : Svm.Machine) (r1 r2 : Svm.Reg) (v : UInt64) (h : r1 ≠ r2) :
    (m.setReg r1 v).getReg r2 = m.getReg r2 := by
  have hNe : r1.val ≠ r2.val := fun heq => h (Fin.ext heq)
  simp [Svm.Machine.setReg, Svm.Machine.getReg, hNe]

/-- Existential step for any in-bounds input load (`sz = .q` or `.b`). -/
private theorem step_load {σ : Type} (h : Svm.SyscallHandler σ)
    (m : Svm.Machine) (cu : Nat) (env : σ)
    (pc : Nat) (sz : Svm.MemSz) (d src : Svm.Reg) (off : Nat) (w : UInt64)
    (buf : ByteArray) (baseOff : Nat)
    (hPc : m.pc = pc) (hW : prodTextWords[pc]? = some w)
    (hDec : Svm.decode .v3 (Svm.RawInstr.ofWord w) = some (.load sz d src (UInt16.ofNat off)))
    (hSrc : m.getReg src = Svm.inputRegionStart + UInt64.ofNat baseOff)
    (hFlat : m.mem.input = Svm.FlatInput.regions buf)
    (hOff15 : off < 2 ^ 15) (hFit : baseOff + off + sz.bytes ≤ buf.size) (h32 : baseOff + off < 2 ^ 32) :
    ∃ m' : Svm.Machine,
      Svm.run prodProgram h { toMachine := m, cu := cu + 1 } env =
        Svm.run prodProgram h { toMachine := m', cu := cu } env ∧
      m'.pc = pc + 1 ∧ m'.frames = m.frames ∧ m'.mem = m.mem ∧
      m'.getReg d = Svm.loadLE64 buf (baseOff + off) sz.bytes ∧
      ∀ r, r ≠ d → m'.getReg r = m.getReg r := by
  rcases prod_elf_loads_and_verifies with ⟨_, _, _, _, _, _, _, hVer, _, _, hTxt, _⟩
  refine ⟨(m.setReg d (Svm.loadLE64 buf (baseOff + off) sz.bytes)).advance, ?_, ?_, rfl, rfl,
          getReg_setReg_self _ _ _, fun r hr => getReg_setReg_ne _ _ _ _ hr.symm⟩
  · apply svm_run_step_next
    unfold Svm.step
    rw [hTxt, hPc, hW, hVer]; dsimp only
    rw [hDec]; dsimp only [Svm.exec]
    have hAddr : m.getReg src + Svm.sx16 (UInt16.ofNat off) =
        Svm.inputRegionStart + UInt64.ofNat (baseOff + off) := by
      rw [hSrc]; exact u64_add_off_eq baseOff off hOff15 h32
    have hTr : m.mem.translate prodProgram.memCfg (Svm.inputRegionStart + UInt64.ofNat (baseOff + off)) sz.bytes false =
        some ⟨.input 0, baseOff + off⟩ :=
      Svm.FlatInput.translate hFlat prodProgram.memCfg (baseOff + off) sz.bytes false h32 hFit
    rw [hAddr, hTr]
    dsimp only [Svm.ExecResult.withCu, Svm.Memory.load]
    rw [Svm.FlatInput.bytes_eq hFlat]
  · simp [Svm.Machine.advance, Svm.Machine.setPc, Svm.Machine.setReg, hPc]

private theorem step_load_q {σ : Type} (h : Svm.SyscallHandler σ)
    (m : Svm.Machine) (cu : Nat) (env : σ)
    (pc : Nat) (d src : Svm.Reg) (off : Nat) (w : UInt64)
    (buf : ByteArray) (baseOff : Nat)
    (hPc : m.pc = pc) (hW : prodTextWords[pc]? = some w)
    (hDec : Svm.decode .v3 (Svm.RawInstr.ofWord w) = some (.load .q d src (UInt16.ofNat off)))
    (hSrc : m.getReg src = Svm.inputRegionStart + UInt64.ofNat baseOff)
    (hFlat : m.mem.input = Svm.FlatInput.regions buf)
    (hOff15 : off < 2 ^ 15) (hFit : baseOff + off + 8 ≤ buf.size) (h32 : baseOff + off < 2 ^ 32) :
    ∃ m' : Svm.Machine,
      Svm.run prodProgram h { toMachine := m, cu := cu + 1 } env =
        Svm.run prodProgram h { toMachine := m', cu := cu } env ∧
      m'.pc = pc + 1 ∧ m'.frames = m.frames ∧ m'.mem = m.mem ∧
      m'.getReg d = Svm.loadLE64 buf (baseOff + off) 8 ∧
      ∀ r, r ≠ d → m'.getReg r = m.getReg r :=
  step_load h m cu env pc .q d src off w buf baseOff hPc hW hDec hSrc hFlat hOff15 hFit h32

private theorem step_load_b {σ : Type} (h : Svm.SyscallHandler σ)
    (m : Svm.Machine) (cu : Nat) (env : σ)
    (pc : Nat) (d src : Svm.Reg) (off : Nat) (w : UInt64)
    (buf : ByteArray) (baseOff : Nat)
    (hPc : m.pc = pc) (hW : prodTextWords[pc]? = some w)
    (hDec : Svm.decode .v3 (Svm.RawInstr.ofWord w) = some (.load .b d src (UInt16.ofNat off)))
    (hSrc : m.getReg src = Svm.inputRegionStart + UInt64.ofNat baseOff)
    (hFlat : m.mem.input = Svm.FlatInput.regions buf)
    (hOff15 : off < 2 ^ 15) (hFit : baseOff + off + 1 ≤ buf.size) (h32 : baseOff + off < 2 ^ 32) :
    ∃ m' : Svm.Machine,
      Svm.run prodProgram h { toMachine := m, cu := cu + 1 } env =
        Svm.run prodProgram h { toMachine := m', cu := cu } env ∧
      m'.pc = pc + 1 ∧ m'.frames = m.frames ∧ m'.mem = m.mem ∧
      m'.getReg d = Svm.loadLE64 buf (baseOff + off) 1 ∧
      ∀ r, r ≠ d → m'.getReg r = m.getReg r :=
  step_load h m cu env pc .b d src off w buf baseOff hPc hW hDec hSrc hFlat hOff15 hFit h32

/-- Existential step for an in-bounds 8-byte input store (`stxq`). -/
private theorem step_store_q {σ : Type} (h : Svm.SyscallHandler σ)
    (m : Svm.Machine) (cu : Nat) (env : σ)
    (pc : Nat) (d src : Svm.Reg) (off : Nat) (w : UInt64)
    (buf : ByteArray) (baseOff : Nat)
    (hPc : m.pc = pc) (hW : prodTextWords[pc]? = some w)
    (hDec : Svm.decode .v3 (Svm.RawInstr.ofWord w) = some (.store .q d (UInt16.ofNat off) (.reg src)))
    (hDst : m.getReg d = Svm.inputRegionStart + UInt64.ofNat baseOff)
    (hFlat : m.mem.input = Svm.FlatInput.regions buf)
    (hOff15 : off < 2 ^ 15) (hFit : baseOff + off + 8 ≤ buf.size) (h32 : baseOff + off < 2 ^ 32) :
    ∃ m' : Svm.Machine,
      Svm.run prodProgram h { toMachine := m, cu := cu + 1 } env =
        Svm.run prodProgram h { toMachine := m', cu := cu } env ∧
      m'.pc = pc + 1 ∧ m'.frames = m.frames ∧
      m'.mem.input = Svm.FlatInput.regions (Svm.storeLE buf (baseOff + off) (m.getReg src).toNat 8) ∧
      ∀ r, m'.getReg r = m.getReg r := by
  rcases prod_elf_loads_and_verifies with ⟨_, _, _, _, _, _, _, hVer, hNoVas, _, hTxt, _⟩
  refine ⟨(m.setMem (m.mem.store ⟨.input 0, baseOff + off⟩ 8 (m.getReg src))).advance,
          ?_, ?_, rfl, Svm.FlatInput.store hFlat (baseOff + off) 8 (m.getReg src), fun _ => rfl⟩
  · apply svm_run_step_next
    unfold Svm.step
    rw [hTxt, hPc, hW, hVer]; dsimp only
    rw [hDec]; dsimp only [Svm.exec, Svm.Operand.sx, Svm.MemSz.bytes]
    have hGrow : m.mem.growForWrite prodProgram.memCfg (m.getReg d + Svm.sx16 (UInt16.ofNat off)) 8 = m.mem := by
      simp [Svm.Memory.growForWrite, Svm.Program.memCfg, hNoVas]
    rw [hGrow]
    have hAddr : m.getReg d + Svm.sx16 (UInt16.ofNat off) =
        Svm.inputRegionStart + UInt64.ofNat (baseOff + off) := by
      rw [hDst]; exact u64_add_off_eq baseOff off hOff15 h32
    have hTr : m.mem.translate prodProgram.memCfg (Svm.inputRegionStart + UInt64.ofNat (baseOff + off)) 8 true =
        some ⟨.input 0, baseOff + off⟩ :=
      Svm.FlatInput.translate hFlat prodProgram.memCfg (baseOff + off) 8 true h32 hFit
    rw [hAddr, hTr]; rfl
  · simp [Svm.Machine.advance, Svm.Machine.setPc, Svm.Machine.setMem, hPc]

/-- Existential step for any 64-bit ALU instruction. -/
private theorem step_alu64 {σ : Type} (h : Svm.SyscallHandler σ)
    (m : Svm.Machine) (cu : Nat) (env : σ)
    (pc : Nat) (op : Svm.AluOp) (d : Svm.Reg) (src : Svm.Operand) (w val : UInt64)
    (hPc : m.pc = pc) (hW : prodTextWords[pc]? = some w)
    (hDec : Svm.decode .v3 (Svm.RawInstr.ofWord w) = some (.alu .w64 op d src))
    (hEval : Svm.aluEval .v3 .w64 op src.isImm (m.getReg d) (src.sx m) = .ok val) :
    ∃ m' : Svm.Machine,
      Svm.run prodProgram h { toMachine := m, cu := cu + 1 } env =
        Svm.run prodProgram h { toMachine := m', cu := cu } env ∧
      m'.pc = pc + 1 ∧ m'.frames = m.frames ∧ m'.mem = m.mem ∧
      m'.getReg d = val ∧ ∀ r, r ≠ d → m'.getReg r = m.getReg r := by
  rcases prod_elf_loads_and_verifies with ⟨_, _, _, _, _, _, _, hVer, _, _, hTxt, _⟩
  refine ⟨(m.setReg d val).advance, ?_, ?_, rfl, rfl,
          getReg_setReg_self _ _ _, fun r hr => getReg_setReg_ne _ _ _ _ hr.symm⟩
  · apply svm_run_step_next
    unfold Svm.step
    rw [hTxt, hPc, hW, hVer]; dsimp only
    rw [hDec]; dsimp only [Svm.exec]
    rw [hVer, hEval]; rfl
  · simp [Svm.Machine.advance, Svm.Machine.setPc, Svm.Machine.setReg, hPc]

/-- Existential step for a taken conditional 64-bit jump. -/
private theorem step_jmp_taken {σ : Type} (h : Svm.SyscallHandler σ)
    (m : Svm.Machine) (cu : Nat) (env : σ)
    (pc targetPc : Nat) (c : Svm.Cond) (d : Svm.Reg) (src : Svm.Operand) (off : Svm.U16) (w : UInt64)
    (hPc : m.pc = pc) (hW : prodTextWords[pc]? = some w)
    (hDec : Svm.decode .v3 (Svm.RawInstr.ofWord w) = some (.jmp .w64 c d src off))
    (hCond : c.eval (m.getReg d) (src.sx m) = true)
    (hTgt : Svm.jumpTarget pc off = targetPc) :
    ∃ m' : Svm.Machine,
      Svm.run prodProgram h { toMachine := m, cu := cu + 1 } env =
        Svm.run prodProgram h { toMachine := m', cu := cu } env ∧
      m'.pc = targetPc ∧ m'.frames = m.frames ∧ m'.mem = m.mem ∧
      ∀ r, m'.getReg r = m.getReg r := by
  rcases prod_elf_loads_and_verifies with ⟨_, _, _, _, _, _, _, hVer, _, _, hTxt, _⟩
  refine ⟨m.setPc targetPc, ?_, rfl, rfl, rfl, fun _ => rfl⟩
  apply svm_run_step_next
  unfold Svm.step
  rw [hTxt, hPc, hW, hVer]; dsimp only
  rw [hDec]; dsimp only [Svm.exec]
  rw [hPc, hCond, hTgt]; rfl

/-- Existential step for a not-taken conditional 64-bit jump. -/
private theorem step_jmp_not_taken {σ : Type} (h : Svm.SyscallHandler σ)
    (m : Svm.Machine) (cu : Nat) (env : σ)
    (pc : Nat) (c : Svm.Cond) (d : Svm.Reg) (src : Svm.Operand) (off : Svm.U16) (w : UInt64)
    (hPc : m.pc = pc) (hW : prodTextWords[pc]? = some w)
    (hDec : Svm.decode .v3 (Svm.RawInstr.ofWord w) = some (.jmp .w64 c d src off))
    (hCond : c.eval (m.getReg d) (src.sx m) = false) :
    ∃ m' : Svm.Machine,
      Svm.run prodProgram h { toMachine := m, cu := cu + 1 } env =
        Svm.run prodProgram h { toMachine := m', cu := cu } env ∧
      m'.pc = pc + 1 ∧ m'.frames = m.frames ∧ m'.mem = m.mem ∧
      ∀ r, m'.getReg r = m.getReg r := by
  rcases prod_elf_loads_and_verifies with ⟨_, _, _, _, _, _, _, hVer, _, _, hTxt, _⟩
  refine ⟨m.advance, ?_, by simp [Svm.Machine.advance, Svm.Machine.setPc, hPc], rfl, rfl, fun _ => rfl⟩
  apply svm_run_step_next
  unfold Svm.step
  rw [hTxt, hPc, hW, hVer]; dsimp only
  rw [hDec]; dsimp only [Svm.exec]
  rw [hPc, hCond]; rfl

/-- Existential step for `lddw`. -/
private theorem step_lddw {σ : Type} (h : Svm.SyscallHandler σ)
    (m : Svm.Machine) (cu : Nat) (env : σ)
    (pc : Nat) (d : Svm.Reg) (immLo : Svm.U32) (w1 w2 val : UInt64)
    (hPc : m.pc = pc) (hW1 : prodTextWords[pc]? = some w1) (hW2 : prodTextWords[pc + 1]? = some w2)
    (hDec : Svm.decode .v3 (Svm.RawInstr.ofWord w1) = some (.lddw d immLo))
    (hVal : Svm.zx32 immLo ||| (Svm.zx32 (Svm.RawInstr.ofWord w2).imm <<< 32) = val) :
    ∃ m' : Svm.Machine,
      Svm.run prodProgram h { toMachine := m, cu := cu + 1 } env =
        Svm.run prodProgram h { toMachine := m', cu := cu } env ∧
      m'.pc = pc + 2 ∧ m'.frames = m.frames ∧ m'.mem = m.mem ∧
      m'.getReg d = val ∧ ∀ r, r ≠ d → m'.getReg r = m.getReg r := by
  rcases prod_elf_loads_and_verifies with ⟨_, _, _, _, _, _, _, hVer, _, _, hTxt, _⟩
  refine ⟨(m.setReg d val).advance 2, ?_, ?_, rfl, rfl,
          getReg_setReg_self _ _ _, fun r hr => getReg_setReg_ne _ _ _ _ hr.symm⟩
  · apply svm_run_step_next
    unfold Svm.step
    rw [hTxt, hPc, hW1, hVer]; dsimp only
    rw [hDec]; dsimp only [Svm.exec]
    rw [hTxt, hPc, hW2]; dsimp only [Svm.ExecResult.withCu]
    rw [hVal]
  · simp [Svm.Machine.advance, Svm.Machine.setPc, Svm.Machine.setReg, hPc]

/-- Exit step at top-level (`frames = []`). -/
private theorem step_exit {σ : Type} (h : Svm.SyscallHandler σ)
    (m : Svm.Machine) (cu : Nat) (env : σ) (pc : Nat) (w : UInt64)
    (hPc : m.pc = pc) (hTop : m.frames = [])
    (hW : prodTextWords[pc]? = some w)
    (hDec : Svm.decode .v3 (Svm.RawInstr.ofWord w) = some .exit) :
    Svm.run prodProgram h { toMachine := m, cu := cu + 1 } env =
      .exit { toMachine := m, cu := cu } env := by
  rcases prod_elf_loads_and_verifies with ⟨_, _, _, _, _, _, _, hVer, _, _, hTxt, _⟩
  apply svm_run_step_exit
  unfold Svm.step
  rw [hTxt, hPc, hW, hVer]; dsimp only
  rw [hDec]; dsimp only [Svm.exec]
  rw [hTop]; rfl

/-! ### 2. Shared 40-CU Prefix (PC 0 → PC 65) on ANY Valid 1-Account Writable Owned Counter Buffer -/

/-- Minimal, transparent flat-input preconditions for a valid 1-account counter invocation
    on `prodProgram` (NO compiler internals, NO `ProgramLoadedFull`, NO `.stuck => True`!):
    - `buf` holds a flat 1-account Solana input buffer (`10392 + ixLen ≤ buf.size ≤ 2^32`)
    - `numAccounts = 1` at `[0, 8)`, non-duplicate marker `255` at `[8, 9)`, writable `≠ 0` at `[10, 11)`
    - 8-byte account data (`dataLen = 8` at `[88, 96)`)
    - `ixLen ≥ 1` at `[10352, 10360)`
    - 32-byte `owner` at `[48, 80)` matches 32-byte `progId` at `[10360 + ixLen, 10392 + ixLen)` -/
structure ValidCounterFlatInput (buf : ByteArray) (ixLen : Nat) : Prop where
  ix_pos : 1 ≤ ixLen
  buf_ge : 10392 + ixLen ≤ buf.size
  buf_le : buf.size ≤ 2 ^ 32
  num_accounts : Svm.loadLE64 buf 0 8 = 1
  not_dup : Svm.loadLE64 buf 8 1 = 255
  writable : Svm.loadLE64 buf 10 1 ≠ 0
  data_len : Svm.loadLE64 buf 88 8 = 8
  ix_len : Svm.loadLE64 buf 10352 8 = UInt64.ofNat ixLen
  owner_w0 : Svm.loadLE64 buf 48 8 = Svm.loadLE64 buf (10360 + ixLen) 8
  owner_w1 : Svm.loadLE64 buf 56 8 = Svm.loadLE64 buf (10368 + ixLen) 8
  owner_w2 : Svm.loadLE64 buf 64 8 = Svm.loadLE64 buf (10376 + ixLen) 8
  owner_w3 : Svm.loadLE64 buf 72 8 = Svm.loadLE64 buf (10384 + ixLen) 8

/-- **40-CU Prefix Stepping Lemma (PC 0 → PC 65)**:
    Steps the ACTUAL shipped 1,160-byte `prodProgram` from entry (`pc = 0`) straight to the
    opcode dispatch point (`pc = 65`) in **EXACTLY 40 CU** with ZERO faults, preserving `mem`,
    `frames = []`, `r1 = 0x400000000`, `r2 = ixLen`, and `r4 = 0x400000000 + 10352`! -/
theorem prod_elf_fault_free_prefix {σ : Type} (h : Svm.SyscallHandler σ)
    (m0 : Svm.Machine) (cuRem : Nat) (env : σ) (buf : ByteArray) (ixLen : Nat)
    (hPc0 : m0.pc = 0) (hTop0 : m0.frames = [])
    (hR1 : m0.getReg 1 = Svm.inputRegionStart)
    (hFlat : m0.mem.input = Svm.FlatInput.regions buf)
    (hValid : ValidCounterFlatInput buf ixLen) :
    ∃ m65 : Svm.Machine,
      Svm.run prodProgram h { toMachine := m0, cu := cuRem + 40 } env =
        Svm.run prodProgram h { toMachine := m65, cu := cuRem } env ∧
      m65.pc = 65 ∧
      m65.frames = [] ∧
      m65.mem = m0.mem ∧
      m65.getReg 1 = Svm.inputRegionStart ∧
      m65.getReg 2 = UInt64.ofNat ixLen ∧
      m65.getReg 4 = Svm.inputRegionStart + UInt64.ofNat 10352 := by
  have hBufGe := hValid.buf_ge
  have hBufLe := hValid.buf_le
  have hIxPos := hValid.ix_pos
  have hR1Base : m0.getReg 1 = Svm.inputRegionStart + UInt64.ofNat 0 := by rw [hR1]; simp
  -- Step 0..5: PC 0 → PC 9
  rcases step_load_q h m0 (cuRem + 39) env 0 2 1 0 4729 buf 0
    hPc0 rfl rfl hR1Base hFlat (by decide) (by omega) (by decide) with ⟨m1, s0, pc1, fr1, mem1, r2_1, oth1⟩
  rw [Nat.zero_add, hValid.num_accounts] at r2_1
  have r1_1 : m1.getReg 1 = Svm.inputRegionStart := (oth1 _ (by decide)).trans hR1
  rcases step_jmp_not_taken h m1 (cuRem + 38) env 1 .lt 2 (.imm 1) 98 4301390501
    pc1 rfl rfl (by simp [Svm.Cond.eval, Svm.Operand.sx, r2_1, sx32_1]) with ⟨m2, s1, pc2, fr2, mem2, reg2⟩
  rcases step_alu64 h m2 (cuRem + 37) env 2 .mov 3 (.reg 1) 5055
    Svm.inputRegionStart pc2 rfl rfl (by simp [Svm.aluEval, Svm.Operand.sx, reg2, r1_1, pure, Except.pure]) with
    ⟨m3, s2, pc3, fr3, mem3, r3_3, oth3⟩
  rcases step_alu64 h m3 (cuRem + 36) env 3 .add 3 (.imm 8) 34359739143
    (Svm.inputRegionStart + UInt64.ofNat 8) pc3 rfl rfl
    (by simp [Svm.aluEval, Svm.Operand.sx, r3_3, sx32_8, pure, Except.pure]) with
    ⟨m4, s3, pc4, fr4, mem4, r3_4, oth4⟩
  have r1_4 : m4.getReg 1 = Svm.inputRegionStart + UInt64.ofNat 0 := by
    rw [oth4 _ (by decide), oth3 _ (by decide), reg2, r1_1]; simp
  have r2_4 : m4.getReg 2 = 1 := by
    rw [oth4 _ (by decide), oth3 _ (by decide), reg2, r2_1]
  have fl4 : m4.mem.input = Svm.FlatInput.regions buf := by rw [mem4, mem3, mem2, mem1]; exact hFlat
  rcases step_load_b h m4 (cuRem + 35) env 4 4 1 8 529521 buf 0
    pc4 rfl rfl r1_4 fl4 (by decide) (by omega) (by decide) with ⟨m5, s4, pc5, fr5, mem5, r4_5, oth5⟩
  rw [Nat.zero_add, hValid.not_dup] at r4_5
  rcases step_jmp_taken h m5 (cuRem + 34) env 5 9 .eq 4 (.imm 255) 3 1095216858133
    pc5 rfl rfl (by simp [Svm.Cond.eval, Svm.Operand.sx, r4_5, sx32_255]) (by decide) with
    ⟨m9, s5, pc9, fr9, mem9, reg9⟩
  -- Steps 6..12: PC 9 → PC 28
  have r1_9 : m9.getReg 1 = Svm.inputRegionStart + UInt64.ofNat 0 := (reg9 _).trans ((oth5 _ (by decide)).trans r1_4)
  have r2_9 : m9.getReg 2 = 1 := (reg9 _).trans ((oth5 _ (by decide)).trans r2_4)
  have r3_9 : m9.getReg 3 = Svm.inputRegionStart + UInt64.ofNat 8 := (reg9 _).trans ((oth5 _ (by decide)).trans r3_4)
  have fl9 : m9.mem.input = Svm.FlatInput.regions buf := by rw [mem9, mem5]; exact fl4
  rcases step_load_q h m9 (cuRem + 33) env 9 4 1 88 5772409 buf 0
    pc9 rfl rfl r1_9 fl9 (by decide) (by omega) (by decide) with ⟨m10, s6, pc10, fr10, mem10, r4_10, oth10⟩
  rw [Nat.zero_add, hValid.data_len] at r4_10
  rcases step_alu64 h m10 (cuRem + 32) env 10 .add 4 (.imm 10343) 44422846743559
    ((8 : UInt64) + UInt64.ofNat 10343) pc10 rfl rfl
    (by simp [Svm.aluEval, Svm.Operand.sx, r4_10, sx32_10343, pure, Except.pure]) with
    ⟨m11, s7, pc11, fr11, mem11, r4_11, oth11⟩
  rcases step_alu64 h m11 (cuRem + 31) env 11 .and 4 (.imm 4294967288) 18446744039349814359
    (UInt64.ofNat 10344) pc11 rfl rfl
    (by simp [Svm.aluEval, Svm.Operand.sx, r4_11, sx32_m8, pure, Except.pure]) with
    ⟨m12, s8, pc12, fr12, mem12, r4_12, oth12⟩
  have r3_12 : m12.getReg 3 = Svm.inputRegionStart + UInt64.ofNat 8 := by
    rw [oth12 _ (by decide), oth11 _ (by decide), oth10 _ (by decide), r3_9]
  rcases step_alu64 h m12 (cuRem + 30) env 12 .add 3 (.reg 4) 17167
    (Svm.inputRegionStart + UInt64.ofNat 10352) pc12 rfl rfl
    (by simp only [Svm.aluEval, Svm.Operand.sx, r3_12, r4_12, pure, Except.pure]; rw [u64_add_u64_input 8 10344 (by decide)]) with
    ⟨m13, s9, pc13, fr13, mem13, r3_13, oth13⟩
  rcases step_alu64 h m13 (cuRem + 29) env 13 .mov 4 (.reg 3) 13503
    (Svm.inputRegionStart + UInt64.ofNat 10352) pc13 rfl rfl
    (by simp [Svm.aluEval, Svm.Operand.sx, r3_13, pure, Except.pure]) with
    ⟨m14, s10, pc14, fr14, mem14, r4_14, oth14⟩
  have r2_14 : m14.getReg 2 = 1 := by
    rw [oth14 _ (by decide), oth13 _ (by decide), oth12 _ (by decide), oth11 _ (by decide), oth10 _ (by decide), r2_9]
  rcases step_alu64 h m14 (cuRem + 28) env 14 .add 2 (.imm 4294967295) 18446744069414584839
    0 pc14 rfl rfl (by simp [Svm.aluEval, Svm.Operand.sx, r2_14, sx32_m1, one_add_m1, pure, Except.pure]) with
    ⟨m15, s11, pc15, fr15, mem15, r2_15, oth15⟩
  rcases step_jmp_taken h m15 (cuRem + 27) env 15 28 .eq 2 (.imm 0) 12 786965
    pc15 rfl rfl (by simp [Svm.Cond.eval, Svm.Operand.sx, r2_15, sx32_0]) (by decide) with
    ⟨m28, s12, pc28, fr28, mem28, reg28⟩
  -- Steps 13..18: PC 28 → PC 34
  have r1_28 : m28.getReg 1 = Svm.inputRegionStart + UInt64.ofNat 0 := by
    rw [reg28, oth15 _ (by decide), oth14 _ (by decide), oth13 _ (by decide), oth12 _ (by decide),
        oth11 _ (by decide), oth10 _ (by decide), r1_9]
  have r4_28 : m28.getReg 4 = Svm.inputRegionStart + UInt64.ofNat 10352 := by
    rw [reg28, oth15 _ (by decide), r4_14]
  have fl28 : m28.mem.input = Svm.FlatInput.regions buf := by
    rw [mem28, mem15, mem14, mem13, mem12, mem11, mem10]; exact fl9
  rcases step_load_q h m28 (cuRem + 26) env 28 2 4 0 17017 buf 10352
    pc28 rfl rfl r4_28 fl28 (by decide) (by omega) (by decide) with ⟨m29, s13, pc29, fr29, mem29, r2_29, oth29⟩
  rw [Nat.add_zero, hValid.ix_len] at r2_29
  have r1_29 : m29.getReg 1 = Svm.inputRegionStart + UInt64.ofNat 0 := (oth29 _ (by decide)).trans r1_28
  rcases step_load_b h m29 (cuRem + 25) env 29 3 1 10 660337 buf 0
    pc29 rfl rfl r1_29 (by rw [mem29]; exact fl28) (by decide) (by omega) (by decide) with
    ⟨m30, s14, pc30, fr30, mem30, r3_30, oth30⟩
  rw [Nat.zero_add] at r3_30
  rcases step_jmp_not_taken h m30 (cuRem + 24) env 30 .eq 3 (.imm 0) 66 4326165
    pc30 rfl rfl (by simp only [Svm.Cond.eval, Svm.Operand.sx, r3_30, sx32_0, beq_eq_false_iff_ne]; exact hValid.writable) with
    ⟨m31, s15, pc31, fr31, mem31, reg31⟩
  have r4_31 : m31.getReg 4 = Svm.inputRegionStart + UInt64.ofNat 10352 := by
    rw [reg31, oth30 _ (by decide), oth29 _ (by decide), r4_28]
  rcases step_alu64 h m31 (cuRem + 23) env 31 .mov 3 (.reg 4) 17343
    (Svm.inputRegionStart + UInt64.ofNat 10352) pc31 rfl rfl
    (by simp [Svm.aluEval, Svm.Operand.sx, r4_31, pure, Except.pure]) with
    ⟨m32, s16, pc32, fr32, mem32, r3_32, oth32⟩
  rcases step_alu64 h m32 (cuRem + 22) env 32 .add 3 (.imm 8) 34359739143
    (Svm.inputRegionStart + UInt64.ofNat 10360) pc32 rfl rfl
    (by simp only [Svm.aluEval, Svm.Operand.sx, r3_32, sx32_8, pure, Except.pure]; rw [u64_add_u64_input 10352 8 (by decide)]) with
    ⟨m33, s17, pc33, fr33, mem33, r3_33, oth33⟩
  have r2_33 : m33.getReg 2 = UInt64.ofNat ixLen := by
    rw [oth33 _ (by decide), oth32 _ (by decide), reg31, oth30 _ (by decide), r2_29]
  rcases step_alu64 h m33 (cuRem + 21) env 33 .add 3 (.reg 2) 8975
    (Svm.inputRegionStart + UInt64.ofNat (10360 + ixLen)) pc33 rfl rfl
    (by simp only [Svm.aluEval, Svm.Operand.sx, r3_33, r2_33, pure, Except.pure]; rw [u64_add_u64_input 10360 ixLen (by omega)]) with
    ⟨m34, s18, pc34, fr34, mem34, r3_34, oth34⟩
  -- Steps 19..23: owner word 0 == progId word 0 (PC 34 → PC 41)
  have r1_34 : m34.getReg 1 = Svm.inputRegionStart + UInt64.ofNat 0 := by
    rw [oth34 _ (by decide), oth33 _ (by decide), oth32 _ (by decide), reg31, oth30 _ (by decide), r1_29]
  have r2_34 : m34.getReg 2 = UInt64.ofNat ixLen := (oth34 _ (by decide)).trans r2_33
  have r4_34 : m34.getReg 4 = Svm.inputRegionStart + UInt64.ofNat 10352 := by
    rw [oth34 _ (by decide), oth33 _ (by decide), oth32 _ (by decide), r4_31]
  have fl34 : m34.mem.input = Svm.FlatInput.regions buf := by
    rw [mem34, mem33, mem32, mem31, mem30, mem29]; exact fl28
  rcases step_load_q h m34 (cuRem + 20) env 34 5 1 48 3151225 buf 0
    pc34 rfl rfl r1_34 fl34 (by decide) (by omega) (by decide) with ⟨m35, s19, pc35, fr35, mem35, r5_35, oth35⟩
  rw [Nat.zero_add] at r5_35
  rcases step_load_q h m35 (cuRem + 19) env 35 6 3 0 13945 buf (10360 + ixLen)
    pc35 rfl rfl ((oth35 _ (by decide)).trans r3_34) (by rw [mem35]; exact fl34) (by decide) (by omega) (by omega) with
    ⟨m36, s20, pc36, fr36, mem36, r6_36, oth36⟩
  rw [Nat.add_zero] at r6_36
  rcases step_alu64 h m36 (cuRem + 18) env 36 .mov 7 (.imm 1) 4294969271
    1 pc36 rfl rfl (by simp [Svm.aluEval, Svm.Operand.sx, sx32_1, pure, Except.pure]) with
    ⟨m37, s21, pc37, fr37, mem37, _, oth37⟩
  have r5_37 : m37.getReg 5 = Svm.loadLE64 buf 48 8 := (oth37 _ (by decide)).trans ((oth36 _ (by decide)).trans r5_35)
  have r6_37 : m37.getReg 6 = Svm.loadLE64 buf (10360 + ixLen) 8 := (oth37 _ (by decide)).trans r6_36
  rcases step_jmp_taken h m37 (cuRem + 17) env 37 39 .eq 5 (.reg 6) 1 91421
    pc37 rfl rfl (by simp [Svm.Cond.eval, Svm.Operand.sx, r5_37, r6_37, hValid.owner_w0]) (by decide) with
    ⟨m39, s22, pc39, fr39, mem39, reg39⟩
  rcases step_jmp_taken h m39 (cuRem + 16) env 39 41 .eq 5 (.reg 6) 1 91421
    pc39 rfl rfl (by simp [Svm.Cond.eval, Svm.Operand.sx, reg39, r5_37, r6_37, hValid.owner_w0]) (by decide) with
    ⟨m41, s23, pc41, fr41, mem41, reg41⟩
  -- Steps 24..26: owner word 1 == progId word 1 (PC 41 → PC 46)
  have r1_41 : m41.getReg 1 = Svm.inputRegionStart + UInt64.ofNat 0 := by
    rw [reg41, reg39, oth37 _ (by decide), oth36 _ (by decide), oth35 _ (by decide), r1_34]
  have r2_41 : m41.getReg 2 = UInt64.ofNat ixLen := by
    rw [reg41, reg39, oth37 _ (by decide), oth36 _ (by decide), oth35 _ (by decide), r2_34]
  have r3_41 : m41.getReg 3 = Svm.inputRegionStart + UInt64.ofNat (10360 + ixLen) := by
    rw [reg41, reg39, oth37 _ (by decide), oth36 _ (by decide), oth35 _ (by decide), r3_34]
  have r4_41 : m41.getReg 4 = Svm.inputRegionStart + UInt64.ofNat 10352 := by
    rw [reg41, reg39, oth37 _ (by decide), oth36 _ (by decide), oth35 _ (by decide), r4_34]
  have fl41 : m41.mem.input = Svm.FlatInput.regions buf := by
    rw [mem41, mem39, mem37, mem36, mem35]; exact fl34
  rcases step_load_q h m41 (cuRem + 15) env 41 5 1 56 3675513 buf 0
    pc41 rfl rfl r1_41 fl41 (by decide) (by omega) (by decide) with ⟨m42, s24, pc42, fr42, mem42, r5_42, oth42⟩
  rw [Nat.zero_add] at r5_42
  rcases step_load_q h m42 (cuRem + 14) env 42 6 3 8 538233 buf (10360 + ixLen)
    pc42 rfl rfl ((oth42 _ (by decide)).trans r3_41) (by rw [mem42]; exact fl41) (by decide) (by omega) (by omega) with
    ⟨m43, s25, pc43, fr43, mem43, r6_43, oth43⟩
  rw [show 10360 + ixLen + 8 = 10368 + ixLen by omega] at r6_43
  rcases step_jmp_taken h m43 (cuRem + 13) env 43 46 .eq 5 (.reg 6) 2 156957
    pc43 rfl rfl (by simp [Svm.Cond.eval, Svm.Operand.sx, oth43 5 (by decide), r5_42, r6_43, hValid.owner_w1]) (by decide) with
    ⟨m46, s26, pc46, fr46, mem46, reg46⟩
  -- Steps 27..29: owner word 2 == progId word 2 (PC 46 → PC 51)
  have r1_46 : m46.getReg 1 = Svm.inputRegionStart + UInt64.ofNat 0 := by
    rw [reg46, oth43 _ (by decide), oth42 _ (by decide), r1_41]
  have r2_46 : m46.getReg 2 = UInt64.ofNat ixLen := by
    rw [reg46, oth43 _ (by decide), oth42 _ (by decide), r2_41]
  have r3_46 : m46.getReg 3 = Svm.inputRegionStart + UInt64.ofNat (10360 + ixLen) := by
    rw [reg46, oth43 _ (by decide), oth42 _ (by decide), r3_41]
  have r4_46 : m46.getReg 4 = Svm.inputRegionStart + UInt64.ofNat 10352 := by
    rw [reg46, oth43 _ (by decide), oth42 _ (by decide), r4_41]
  have fl46 : m46.mem.input = Svm.FlatInput.regions buf := by rw [mem46, mem43, mem42]; exact fl41
  rcases step_load_q h m46 (cuRem + 12) env 46 5 1 64 4199801 buf 0
    pc46 rfl rfl r1_46 fl46 (by decide) (by omega) (by decide) with ⟨m47, s27, pc47, fr47, mem47, r5_47, oth47⟩
  rw [Nat.zero_add] at r5_47
  rcases step_load_q h m47 (cuRem + 11) env 47 6 3 16 1062521 buf (10360 + ixLen)
    pc47 rfl rfl ((oth47 _ (by decide)).trans r3_46) (by rw [mem47]; exact fl46) (by decide) (by omega) (by omega) with
    ⟨m48, s28, pc48, fr48, mem48, r6_48, oth48⟩
  rw [show 10360 + ixLen + 16 = 10376 + ixLen by omega] at r6_48
  rcases step_jmp_taken h m48 (cuRem + 10) env 48 51 .eq 5 (.reg 6) 2 156957
    pc48 rfl rfl (by simp [Svm.Cond.eval, Svm.Operand.sx, oth48 5 (by decide), r5_47, r6_48, hValid.owner_w2]) (by decide) with
    ⟨m51, s29, pc51, fr51, mem51, reg51⟩
  -- Steps 30..36: owner word 3 == progId word 3 (PC 51 → PC 59)
  have r1_51 : m51.getReg 1 = Svm.inputRegionStart + UInt64.ofNat 0 := by
    rw [reg51, oth48 _ (by decide), oth47 _ (by decide), r1_46]
  have r2_51 : m51.getReg 2 = UInt64.ofNat ixLen := by
    rw [reg51, oth48 _ (by decide), oth47 _ (by decide), r2_46]
  have r3_51 : m51.getReg 3 = Svm.inputRegionStart + UInt64.ofNat (10360 + ixLen) := by
    rw [reg51, oth48 _ (by decide), oth47 _ (by decide), r3_46]
  have r4_51 : m51.getReg 4 = Svm.inputRegionStart + UInt64.ofNat 10352 := by
    rw [reg51, oth48 _ (by decide), oth47 _ (by decide), r4_46]
  have fl51 : m51.mem.input = Svm.FlatInput.regions buf := by rw [mem51, mem48, mem47]; exact fl46
  rcases step_load_q h m51 (cuRem + 9) env 51 5 1 72 4724089 buf 0
    pc51 rfl rfl r1_51 fl51 (by decide) (by omega) (by decide) with ⟨m52, s30, pc52, fr52, mem52, r5_52, oth52⟩
  rw [Nat.zero_add] at r5_52
  rcases step_load_q h m52 (cuRem + 8) env 52 3 3 24 1586041 buf (10360 + ixLen)
    pc52 rfl rfl ((oth52 _ (by decide)).trans r3_51) (by rw [mem52]; exact fl51) (by decide) (by omega) (by omega) with
    ⟨m53, s31, pc53, fr53, mem53, r3_53, oth53⟩
  rw [show 10360 + ixLen + 24 = 10384 + ixLen by omega] at r3_53
  rcases step_alu64 h m53 (cuRem + 7) env 53 .mov 0 (.imm 1) 4294967479
    1 pc53 rfl rfl (by simp [Svm.aluEval, Svm.Operand.sx, sx32_1, pure, Except.pure]) with
    ⟨m54, s32, pc54, fr54, mem54, r0_54, oth54⟩
  rcases step_jmp_taken h m54 (cuRem + 6) env 54 56 .eq 5 (.reg 3) 1 79133
    pc54 rfl rfl (by simp [Svm.Cond.eval, Svm.Operand.sx, oth54 5 (by decide), oth54 3 (by decide), oth53 5 (by decide), r5_52, r3_53, hValid.owner_w3])
    (by decide) with ⟨m56, s33, pc56, fr56, mem56, reg56⟩
  rcases step_alu64 h m56 (cuRem + 5) env 56 .mov 3 (.reg 0) 959
    1 pc56 rfl rfl (by simp [Svm.aluEval, Svm.Operand.sx, reg56, r0_54, pure, Except.pure]) with
    ⟨m57, s34, pc57, fr57, mem57, r3_57, oth57⟩
  rcases step_alu64 h m57 (cuRem + 4) env 57 .mov 7 (.reg 3) 14271
    1 pc57 rfl rfl (by simp [Svm.aluEval, Svm.Operand.sx, r3_57, pure, Except.pure]) with
    ⟨m58, s35, pc58, fr58, mem58, r7_58, oth58⟩
  rcases step_jmp_not_taken h m58 (cuRem + 3) env 58 .eq 7 (.imm 0) 35 2295573
    pc58 rfl rfl (by simp [Svm.Cond.eval, Svm.Operand.sx, r7_58, sx32_0]) with
    ⟨m59, s36, pc59, fr59, mem59, reg59⟩
  -- Steps 37..39: dataLen == 8, ixLen ≥ 1 (PC 59 → PC 65)
  have r1_59 : m59.getReg 1 = Svm.inputRegionStart + UInt64.ofNat 0 := by
    rw [reg59, oth58 _ (by decide), oth57 _ (by decide), reg56, oth54 _ (by decide),
        oth53 _ (by decide), oth52 _ (by decide), r1_51]
  have r2_59 : m59.getReg 2 = UInt64.ofNat ixLen := by
    rw [reg59, oth58 _ (by decide), oth57 _ (by decide), reg56, oth54 _ (by decide),
        oth53 _ (by decide), oth52 _ (by decide), r2_51]
  have r4_59 : m59.getReg 4 = Svm.inputRegionStart + UInt64.ofNat 10352 := by
    rw [reg59, oth58 _ (by decide), oth57 _ (by decide), reg56, oth54 _ (by decide),
        oth53 _ (by decide), oth52 _ (by decide), r4_51]
  have fl59 : m59.mem.input = Svm.FlatInput.regions buf := by
    rw [mem59, mem58, mem57, mem56, mem54, mem53, mem52]; exact fl51
  rcases step_load_q h m59 (cuRem + 2) env 59 3 1 88 5772153 buf 0
    pc59 rfl rfl r1_59 fl59 (by decide) (by omega) (by decide) with ⟨m60, s37, pc60, fr60, mem60, r3_60, oth60⟩
  rw [Nat.zero_add, hValid.data_len] at r3_60
  rcases step_jmp_not_taken h m60 (cuRem + 1) env 60 .ne 3 (.imm 8) 36 34362098517
    pc60 rfl rfl (by simp [Svm.Cond.eval, Svm.Operand.sx, r3_60, sx32_8]) with
    ⟨m61, s38, pc61, fr61, mem61, reg61⟩
  have r2_61 : m61.getReg 2 = UInt64.ofNat ixLen := (reg61 _).trans ((oth60 _ (by decide)).trans r2_59)
  have hGe1 : (Svm.Cond.ge).eval (m61.getReg 2) ((Svm.Operand.imm 1).sx m61) = true := by
    simp only [Svm.Cond.eval, r2_61, Svm.Operand.sx, sx32_1, decide_eq_true_eq]
    apply UInt64.le_iff_toNat_le.mpr
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : ixLen < 2 ^ 64)]
    have h1 : (1 : UInt64).toNat = 1 := by decide
    omega
  rcases step_jmp_taken h m61 cuRem env 61 65 .ge 2 (.imm 1) 3 4295164469
    pc61 rfl rfl hGe1 (by decide) with ⟨m65, s39, pc65, fr65, mem65, reg65⟩
  refine ⟨m65, ?_, pc65, ?_, ?_, ?_, ?_, ?_⟩
  · exact s0.trans (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans
      (s10.trans (s11.trans (s12.trans (s13.trans (s14.trans (s15.trans (s16.trans (s17.trans (s18.trans (s19.trans
      (s20.trans (s21.trans (s22.trans (s23.trans (s24.trans (s25.trans (s26.trans (s27.trans (s28.trans (s29.trans
      (s30.trans (s31.trans (s32.trans (s33.trans (s34.trans (s35.trans (s36.trans (s37.trans (s38.trans s39))))))))))))))))))))))))))))))))))))))
  · rw [fr65, fr61, fr60, fr59, fr58, fr57, fr56, fr54, fr53, fr52, fr51, fr48, fr47, fr46, fr43, fr42, fr41,
        fr39, fr37, fr36, fr35, fr34, fr33, fr32, fr31, fr30, fr29, fr28, fr15, fr14, fr13, fr12, fr11, fr10,
        fr9, fr5, fr4, fr3, fr2, fr1, hTop0]
  · rw [mem65, mem61, mem60, mem59, mem58, mem57, mem56, mem54, mem53, mem52, mem51, mem48, mem47, mem46,
        mem43, mem42, mem41, mem39, mem37, mem36, mem35, mem34, mem33, mem32, mem31, mem30, mem29, mem28,
        mem15, mem14, mem13, mem12, mem11, mem10, mem9, mem5, mem4, mem3, mem2, mem1]
  · have hEq : m65.getReg 1 = Svm.inputRegionStart + UInt64.ofNat 0 :=
      (reg65 _).trans ((reg61 _).trans ((oth60 _ (by decide)).trans r1_59))
    simpa using hEq
  · exact (reg65 _).trans r2_61
  · exact (reg65 _).trans ((reg61 _).trans ((oth60 _ (by decide)).trans r4_59))

/-! ### 3. Direct Non-Partial Fault-Freedom Theorems on Shipped 1,160-Byte ELF (`prodProgram`) -/

/-- **THEOREM 1 (`prod_elf_fault_free_increment`) — Non-Partial Fault-Freedom for `op = 1` (Increment)**:
    On the ACTUAL shipped 1,160-byte `Examples.CertifiedCounter` ELF (`prodProgram` from
    `Svm.Elf.load prodElfBytes`), for ANY valid flat 1-account counter buffer `buf` with `op = 1`,
    ANY counter `cur` with `cur ≤ cur + 1`, ANY `cu ≥ 49`, and ANY `Svm.SyscallHandler σ`:
    1. `Svm.run prodProgram h s0 env` **NEVER FAULTS** (`≠ .fault`) and **NEVER HITS A GAP** (`≠ .gap`),
    2. `Svm.run prodProgram h s0 env` **ALWAYS EXITS** in **EXACTLY 49 CU** (`s'.cu = cu - 49`),
    3. `Svm.Conformance.observe prodProgram h s0 env = { status := .ok, r0 := 0, cu := cu - 49 }`,
    4. The input buffer is updated in-place to `out = Svm.storeLE buf 96 (cur + 1).toNat 8` with
       `Svm.loadLE64 out 96 8 = cur + 1`! -/
theorem prod_elf_fault_free_increment {σ : Type} (h : Svm.SyscallHandler σ)
    (m0 : Svm.Machine) (cu : Nat) (env : σ) (buf : ByteArray) (ixLen : Nat) (cur : UInt64)
    (hPc0 : m0.pc = 0) (hTop0 : m0.frames = [])
    (hR1 : m0.getReg 1 = Svm.inputRegionStart)
    (hFlat : m0.mem.input = Svm.FlatInput.regions buf)
    (hValid : ValidCounterFlatInput buf ixLen)
    (hOp : Svm.loadLE64 buf 10360 1 = 1)
    (hCur : Svm.loadLE64 buf 96 8 = cur)
    (hNoOv : cur ≤ cur + 1)
    (hCu : 49 ≤ cu) :
    (∀ flt sF eF, Svm.run prodProgram h { toMachine := m0, cu := cu } env ≠ .fault flt sF eF) ∧
    (∀ g sG eG, Svm.run prodProgram h { toMachine := m0, cu := cu } env ≠ .gap g sG eG) ∧
    ∃ s' : Svm.VmState,
      Svm.run prodProgram h { toMachine := m0, cu := cu } env = .exit s' env ∧
      s'.cu = cu - 49 ∧
      s'.getReg 0 = 0 ∧
      Svm.Conformance.observe prodProgram h { toMachine := m0, cu := cu } env =
        { status := .ok, r0 := 0, cu := cu - 49 } ∧
      let out := Svm.storeLE buf 96 (cur + 1).toNat 8
      s'.mem.input = Svm.FlatInput.regions out ∧
      out.size = buf.size ∧
      Svm.loadLE64 out 96 8 = cur + 1 := by
  obtain ⟨cuRem, rfl⟩ : ∃ cuRem, cu = cuRem + 49 := ⟨cu - 49, by omega⟩
  have hBufGe := hValid.buf_ge
  have hBufLe := hValid.buf_le
  have hIxPos := hValid.ix_pos
  have hSub49 : cuRem + 49 - 49 = cuRem := by omega
  rcases prod_elf_fault_free_prefix h m0 (cuRem + 9) env buf ixLen hPc0 hTop0 hR1 hFlat hValid with
    ⟨m65, hPref, pc65, fr65, mem65, r1_65, _, r4_65⟩
  have fl65 : m65.mem.input = Svm.FlatInput.regions buf := by rw [mem65]; exact hFlat
  rcases step_load_b h m65 (cuRem + 8) env 65 3 4 8 541553 buf 10352
    pc65 rfl rfl r4_65 fl65 (by decide) (by omega) (by decide) with ⟨m66, s40, pc66, fr66, mem66, r3_66, oth66⟩
  rw [show 10352 + 8 = 10360 from rfl, hOp] at r3_66
  rcases step_jmp_taken h m66 (cuRem + 7) env 66 82 .eq 3 (.imm 1) 15 4295951125
    pc66 rfl rfl (by simp [Svm.Cond.eval, Svm.Operand.sx, r3_66, sx32_1]) (by decide) with
    ⟨m82, s41, pc82, fr82, mem82, reg82⟩
  have r1_82 : m82.getReg 1 = Svm.inputRegionStart + UInt64.ofNat 0 := by
    rw [reg82, oth66 _ (by decide), r1_65]; simp
  have fl82 : m82.mem.input = Svm.FlatInput.regions buf := by rw [mem82, mem66]; exact fl65
  rcases step_load_q h m82 (cuRem + 6) env 82 2 1 96 6296185 buf 0
    pc82 rfl rfl r1_82 fl82 (by decide) (by omega) (by decide) with ⟨m83, s42, pc83, fr83, mem83, r2_83, oth83⟩
  rw [Nat.zero_add, hCur] at r2_83
  rcases step_alu64 h m83 (cuRem + 5) env 83 .mov 3 (.reg 2) 9151
    cur pc83 rfl rfl (by simp [Svm.aluEval, Svm.Operand.sx, r2_83, pure, Except.pure]) with
    ⟨m84, s43, pc84, fr84, mem84, r3_84, oth84⟩
  rcases step_alu64 h m84 (cuRem + 4) env 84 .add 3 (.imm 1) 4294968071
    (cur + 1) pc84 rfl rfl (by simp [Svm.aluEval, Svm.Operand.sx, r3_84, sx32_1, pure, Except.pure]) with
    ⟨m85, s44, pc85, fr85, mem85, r3_85, oth85⟩
  have r2_85 : m85.getReg 2 = cur := (oth85 _ (by decide)).trans ((oth84 _ (by decide)).trans r2_83)
  rcases step_jmp_taken h m85 (cuRem + 3) env 85 89 .le 2 (.reg 3) 3 209597
    pc85 rfl rfl (by simp [Svm.Cond.eval, Svm.Operand.sx, r2_85, r3_85, hNoOv]) (by decide) with
    ⟨m89, s45, pc89, fr89, mem89, reg89⟩
  have r1_89 : m89.getReg 1 = Svm.inputRegionStart + UInt64.ofNat 0 := by
    rw [reg89, oth85 _ (by decide), oth84 _ (by decide), oth83 _ (by decide), r1_82]
  have r3_89 : m89.getReg 3 = cur + 1 := (reg89 _).trans r3_85
  have fl89 : m89.mem.input = Svm.FlatInput.regions buf := by rw [mem89, mem85, mem84, mem83]; exact fl82
  rcases step_store_q h m89 (cuRem + 2) env 89 1 3 96 6304123 buf 0
    pc89 rfl rfl r1_89 fl89 (by decide) (by omega) (by decide) with ⟨m90, s46, pc90, fr90, fl90, _⟩
  rw [Nat.zero_add, r3_89] at fl90
  rcases step_alu64 h m90 (cuRem + 1) env 90 .mov 0 (.imm 0) 183
    0 pc90 rfl rfl (by simp [Svm.aluEval, Svm.Operand.sx, sx32_0, pure, Except.pure]) with
    ⟨m91, s47, pc91, fr91, mem91, r0_91, _⟩
  have fr91_nil : m91.frames = [] := by
    rw [fr91, fr90, fr89, fr85, fr84, fr83, fr82, fr66, fr65]
  have s48 := step_exit h m91 cuRem env 91 149 pc91 fr91_nil rfl rfl
  have hExit : Svm.run prodProgram h { toMachine := m0, cu := cuRem + 49 } env =
      .exit { toMachine := m91, cu := cuRem } env :=
    (show cuRem + 49 = (cuRem + 9) + 40 by omega) ▸
      hPref.trans (s40.trans (s41.trans (s42.trans (s43.trans (s44.trans (s45.trans (s46.trans (s47.trans s48))))))))
  rcases prod_elf_loads_and_verifies with ⟨_, _, _, _, _, _, _, _, _, _, _, hVerify⟩
  refine ⟨(fun _ _ _ hF => by rw [hExit] at hF; cases hF),
          (fun _ _ _ hG => by rw [hExit] at hG; cases hG),
          { toMachine := m91, cu := cuRem }, hExit, hSub49.symm, r0_91, ?_, by rw [mem91]; exact fl90,
          Svm.storeLE_size _ _ _ _, ?_⟩
  · unfold Svm.Conformance.observe
    rw [hVerify, hExit]
    simp [r0_91, hSub49]
  · unfold Svm.loadLE64
    rw [Svm.loadLE_storeLE buf 96 (cur + 1).toNat 8 (by omega)]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)),
        Nat.mod_eq_of_lt (cur + 1).toNat_lt]

/-- **THEOREM 2 (`prod_elf_fault_free_add`) — Non-Partial Fault-Freedom for `op = 2` (Add `delta`)**:
    On the ACTUAL shipped 1,160-byte `Examples.CertifiedCounter` ELF (`prodProgram` from
    `Svm.Elf.load prodElfBytes`), for ANY valid flat 1-account counter buffer `buf` with `op = 2`,
    `ixLen ≥ 9`, ANY `cur` and `delta` with `cur ≤ cur + delta`, ANY `cu ≥ 51`, and ANY
    `Svm.SyscallHandler σ`:
    1. `Svm.run prodProgram h s0 env` **NEVER FAULTS** (`≠ .fault`) and **NEVER HITS A GAP** (`≠ .gap`),
    2. `Svm.run prodProgram h s0 env` **ALWAYS EXITS** in **EXACTLY 51 CU** (`s'.cu = cu - 51`),
    3. `Svm.Conformance.observe prodProgram h s0 env = { status := .ok, r0 := 0, cu := cu - 51 }`,
    4. The input buffer is updated in-place to `out = Svm.storeLE buf 96 (cur + delta).toNat 8` with
       `Svm.loadLE64 out 96 8 = cur + delta`! -/
theorem prod_elf_fault_free_add {σ : Type} (h : Svm.SyscallHandler σ)
    (m0 : Svm.Machine) (cu : Nat) (env : σ) (buf : ByteArray) (ixLen : Nat) (cur delta : UInt64)
    (hPc0 : m0.pc = 0) (hTop0 : m0.frames = [])
    (hR1 : m0.getReg 1 = Svm.inputRegionStart)
    (hFlat : m0.mem.input = Svm.FlatInput.regions buf)
    (hValid : ValidCounterFlatInput buf ixLen)
    (hIx9 : 9 ≤ ixLen)
    (hOp : Svm.loadLE64 buf 10360 1 = 2)
    (hDelta : Svm.loadLE64 buf 10361 8 = delta)
    (hCur : Svm.loadLE64 buf 96 8 = cur)
    (hNoOv : cur ≤ cur + delta)
    (hCu : 51 ≤ cu) :
    (∀ flt sF eF, Svm.run prodProgram h { toMachine := m0, cu := cu } env ≠ .fault flt sF eF) ∧
    (∀ g sG eG, Svm.run prodProgram h { toMachine := m0, cu := cu } env ≠ .gap g sG eG) ∧
    ∃ s' : Svm.VmState,
      Svm.run prodProgram h { toMachine := m0, cu := cu } env = .exit s' env ∧
      s'.cu = cu - 51 ∧
      s'.getReg 0 = 0 ∧
      Svm.Conformance.observe prodProgram h { toMachine := m0, cu := cu } env =
        { status := .ok, r0 := 0, cu := cu - 51 } ∧
      let out := Svm.storeLE buf 96 (cur + delta).toNat 8
      s'.mem.input = Svm.FlatInput.regions out ∧
      out.size = buf.size ∧
      Svm.loadLE64 out 96 8 = cur + delta := by
  obtain ⟨cuRem, rfl⟩ : ∃ cuRem, cu = cuRem + 51 := ⟨cu - 51, by omega⟩
  have hBufGe := hValid.buf_ge
  have hBufLe := hValid.buf_le
  have hSub51 : cuRem + 51 - 51 = cuRem := by omega
  rcases prod_elf_fault_free_prefix h m0 (cuRem + 11) env buf ixLen hPc0 hTop0 hR1 hFlat hValid with
    ⟨m65, hPref, pc65, fr65, mem65, r1_65, r2_65, r4_65⟩
  have fl65 : m65.mem.input = Svm.FlatInput.regions buf := by rw [mem65]; exact hFlat
  rcases step_load_b h m65 (cuRem + 10) env 65 3 4 8 541553 buf 10352
    pc65 rfl rfl r4_65 fl65 (by decide) (by omega) (by decide) with ⟨m66, s40, pc66, fr66, mem66, r3_66, oth66⟩
  rw [show 10352 + 8 = 10360 from rfl, hOp] at r3_66
  rcases step_jmp_not_taken h m66 (cuRem + 9) env 66 .eq 3 (.imm 1) 15 4295951125
    pc66 rfl rfl (by simp [Svm.Cond.eval, Svm.Operand.sx, r3_66, sx32_1]) with
    ⟨m67, s41, pc67, fr67, mem67, reg67⟩
  rcases step_jmp_taken h m67 (cuRem + 8) env 67 71 .eq 3 (.imm 2) 3 8590131989
    pc67 rfl rfl (by simp [Svm.Cond.eval, Svm.Operand.sx, reg67, r3_66, sx32_2]) (by decide) with
    ⟨m71, s42, pc71, fr71, mem71, reg71⟩
  have r2_71 : m71.getReg 2 = UInt64.ofNat ixLen := (reg71 _).trans ((reg67 _).trans ((oth66 _ (by decide)).trans r2_65))
  have hGe9 : (Svm.Cond.ge).eval (m71.getReg 2) ((Svm.Operand.imm 9).sx m71) = true := by
    simp only [Svm.Cond.eval, r2_71, Svm.Operand.sx, sx32_9, decide_eq_true_eq]
    apply UInt64.le_iff_toNat_le.mpr
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : ixLen < 2 ^ 64)]
    have h9 : (9 : UInt64).toNat = 9 := by decide
    omega
  rcases step_jmp_taken h m71 (cuRem + 7) env 71 75 .ge 2 (.imm 9) 3 38654902837
    pc71 rfl rfl hGe9 (by decide) with ⟨m75, s43, pc75, fr75, mem75, reg75⟩
  have r1_75 : m75.getReg 1 = Svm.inputRegionStart + UInt64.ofNat 0 := by
    rw [reg75, reg71, reg67, oth66 _ (by decide), r1_65]; simp
  have r4_75 : m75.getReg 4 = Svm.inputRegionStart + UInt64.ofNat 10352 := by
    rw [reg75, reg71, reg67, oth66 _ (by decide), r4_65]
  have fl75 : m75.mem.input = Svm.FlatInput.regions buf := by rw [mem75, mem71, mem67, mem66]; exact fl65
  rcases step_load_q h m75 (cuRem + 6) env 75 2 4 9 606841 buf 10352
    pc75 rfl rfl r4_75 fl75 (by decide) (by omega) (by decide) with ⟨m76, s44, pc76, fr76, mem76, r2_76, oth76⟩
  rw [show 10352 + 9 = 10361 from rfl, hDelta] at r2_76
  rcases step_load_q h m76 (cuRem + 5) env 76 3 1 96 6296441 buf 0
    pc76 rfl rfl ((oth76 _ (by decide)).trans r1_75) (by rw [mem76]; exact fl75) (by decide) (by omega) (by decide) with
    ⟨m77, s45, pc77, fr77, mem77, r3_77, oth77⟩
  rw [Nat.zero_add, hCur] at r3_77
  have hComm : delta + cur = cur + delta := UInt64.add_comm delta cur
  rcases step_alu64 h m77 (cuRem + 4) env 77 .add 2 (.reg 3) 12815
    (cur + delta) pc77 rfl rfl
    (by simp [Svm.aluEval, Svm.Operand.sx, oth77 2 (by decide), r2_76, r3_77, hComm, pure, Except.pure]) with
    ⟨m78, s46, pc78, fr78, mem78, r2_78, oth78⟩
  have hNotGt : (Svm.Cond.gt).eval (m78.getReg 3) ((Svm.Operand.reg 2).sx m78) = false := by
    simp only [Svm.Cond.eval, Svm.Operand.sx, oth78 3 (by decide), r3_77, r2_78, decide_eq_false_iff_not]
    intro hGt
    have h1 := UInt64.lt_iff_toNat_lt.mp hGt
    have h2 := UInt64.le_iff_toNat_le.mp hNoOv
    omega
  rcases step_jmp_not_taken h m78 (cuRem + 3) env 78 .gt 3 (.reg 2) 7 467757
    pc78 rfl rfl hNotGt with ⟨m79, s47, pc79, fr79, mem79, reg79⟩
  have r1_79 : m79.getReg 1 = Svm.inputRegionStart + UInt64.ofNat 0 := by
    rw [reg79, oth78 _ (by decide), oth77 _ (by decide), oth76 _ (by decide), r1_75]
  have r2_79 : m79.getReg 2 = cur + delta := (reg79 _).trans r2_78
  have fl79 : m79.mem.input = Svm.FlatInput.regions buf := by rw [mem79, mem78, mem77, mem76]; exact fl75
  rcases step_store_q h m79 (cuRem + 2) env 79 1 2 96 6300027 buf 0
    pc79 rfl rfl r1_79 fl79 (by decide) (by omega) (by decide) with ⟨m80, s48, pc80, fr80, fl80, _⟩
  rw [Nat.zero_add, r2_79] at fl80
  rcases step_alu64 h m80 (cuRem + 1) env 80 .mov 0 (.imm 0) 183
    0 pc80 rfl rfl (by simp [Svm.aluEval, Svm.Operand.sx, sx32_0, pure, Except.pure]) with
    ⟨m81, s49, pc81, fr81, mem81, r0_81, _⟩
  have fr81_nil : m81.frames = [] := by
    rw [fr81, fr80, fr79, fr78, fr77, fr76, fr75, fr71, fr67, fr66, fr65]
  have s50 := step_exit h m81 cuRem env 81 149 pc81 fr81_nil rfl rfl
  have hExit : Svm.run prodProgram h { toMachine := m0, cu := cuRem + 51 } env =
      .exit { toMachine := m81, cu := cuRem } env :=
    (show cuRem + 51 = (cuRem + 11) + 40 by omega) ▸
      hPref.trans (s40.trans (s41.trans (s42.trans (s43.trans (s44.trans (s45.trans (s46.trans (s47.trans (s48.trans (s49.trans s50))))))))))
  rcases prod_elf_loads_and_verifies with ⟨_, _, _, _, _, _, _, _, _, _, _, hVerify⟩
  refine ⟨(fun _ _ _ hF => by rw [hExit] at hF; cases hF),
          (fun _ _ _ hG => by rw [hExit] at hG; cases hG),
          { toMachine := m81, cu := cuRem }, hExit, hSub51.symm, r0_81, ?_, by rw [mem81]; exact fl80,
          Svm.storeLE_size _ _ _ _, ?_⟩
  · unfold Svm.Conformance.observe
    rw [hVerify, hExit]
    simp [r0_81, hSub51]
  · unfold Svm.loadLE64
    rw [Svm.loadLE_storeLE buf 96 (cur + delta).toNat 8 (by omega)]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)),
        Nat.mod_eq_of_lt (cur + delta).toNat_lt]

/-- **THEOREM 3 (`prod_elf_fault_free_reject_no_accounts`) — Non-Partial Fault-Freedom on Rejection Path**:
    When `numAccounts = 0` in ANY flat input buffer (`8 ≤ buf.size ≤ 2^32`) and `cu ≥ 4`,
    `prodProgram` NEVER faults, exits in **EXACTLY 4 CU** with `r0 = 47244640256` (`NotEnoughAccountKeys`),
    and leaves ALL memory 100% untouched (`s'.mem = m0.mem`)! -/
theorem prod_elf_fault_free_reject_no_accounts {σ : Type} (h : Svm.SyscallHandler σ)
    (m0 : Svm.Machine) (cu : Nat) (env : σ) (buf : ByteArray)
    (hPc0 : m0.pc = 0) (hTop0 : m0.frames = [])
    (hR1 : m0.getReg 1 = Svm.inputRegionStart)
    (hFlat : m0.mem.input = Svm.FlatInput.regions buf)
    (hSz8 : 8 ≤ buf.size) (_hSz32 : buf.size ≤ 2 ^ 32)
    (hZero : Svm.loadLE64 buf 0 8 = 0)
    (hCu : 4 ≤ cu) :
    (∀ flt sF eF, Svm.run prodProgram h { toMachine := m0, cu := cu } env ≠ .fault flt sF eF) ∧
    (∀ g sG eG, Svm.run prodProgram h { toMachine := m0, cu := cu } env ≠ .gap g sG eG) ∧
    ∃ s' : Svm.VmState,
      Svm.run prodProgram h { toMachine := m0, cu := cu } env = .exit s' env ∧
      s'.cu = cu - 4 ∧
      s'.getReg 0 = 47244640256 ∧
      Svm.Conformance.observe prodProgram h { toMachine := m0, cu := cu } env =
        { status := .ok, r0 := 47244640256, cu := cu - 4 } ∧
      s'.mem = m0.mem := by
  obtain ⟨cuRem, rfl⟩ : ∃ cuRem, cu = cuRem + 4 := ⟨cu - 4, by omega⟩
  have hSub4 : cuRem + 4 - 4 = cuRem := by omega
  have hR1Base : m0.getReg 1 = Svm.inputRegionStart + UInt64.ofNat 0 := by rw [hR1]; simp
  rcases step_load_q h m0 (cuRem + 3) env 0 2 1 0 4729 buf 0
    hPc0 rfl rfl hR1Base hFlat (by decide) (by omega) (by decide) with ⟨m1, s0, pc1, fr1, mem1, r2_1, _⟩
  rw [Nat.zero_add, hZero] at r2_1
  rcases step_jmp_taken h m1 (cuRem + 2) env 1 100 .lt 2 (.imm 1) 98 4301390501
    pc1 rfl rfl (by simp [Svm.Cond.eval, Svm.Operand.sx, r2_1, sx32_1]) (by decide) with
    ⟨m100, s1, pc100, fr100, mem100, _⟩
  rcases step_lddw h m100 (cuRem + 1) env 100 0 0 24 47244640256 47244640256
    pc100 rfl rfl rfl (by decide) with ⟨m102, s2, pc102, fr102, mem102, r0_102, _⟩
  have fr102_nil : m102.frames = [] := by rw [fr102, fr100, fr1, hTop0]
  have s3 := step_exit h m102 cuRem env 102 149 pc102 fr102_nil rfl rfl
  have hExit : Svm.run prodProgram h { toMachine := m0, cu := cuRem + 4 } env =
      .exit { toMachine := m102, cu := cuRem } env :=
    s0.trans (s1.trans (s2.trans s3))
  rcases prod_elf_loads_and_verifies with ⟨_, _, _, _, _, _, _, _, _, _, _, hVerify⟩
  refine ⟨(fun _ _ _ hF => by rw [hExit] at hF; cases hF),
          (fun _ _ _ hG => by rw [hExit] at hG; cases hG),
          { toMachine := m102, cu := cuRem }, hExit, hSub4.symm, r0_102, ?_, by rw [mem102, mem100, mem1]⟩
  unfold Svm.Conformance.observe
  rw [hVerify, hExit]
  simp [r0_102, hSub4]

end EquivAsymmetricSvm
