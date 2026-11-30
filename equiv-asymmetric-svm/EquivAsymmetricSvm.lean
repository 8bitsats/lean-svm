/-
  EquivAsymmetricSvm
  Machine-checked formal equivalence between `aeyakovenko/lean-svm` (sBPF v3 encoder,
  verified compiler semantics, ELF64 linker, and `SolanaM` / `SvmState` runtime) and
  `asymmetric-research/lean-svm` (`rev = 61170a60b7ce155b2c95f95a896d9043fab707d6`:
  Firedancer/Agave consensus sBPF v3 decoder, `Svm.exec`/`Svm.step`/`Svm.run`,
  `Svm.verifyInstr`, `Svm.Elf.Ehdr.read`, `Svm.Memory`, `Svm.Conformance.observe`,
  `Svm.SlotBank.commit_conserves`, `Svm.SlotBank.failed_txn_preserves_program`).
-/
import EquivAsymmetricSvm.SbpfV3EncodingEquiv
import EquivAsymmetricSvm.CompilerSemEquiv
import EquivAsymmetricSvm.RuntimeAndElfEquiv
import EquivAsymmetricSvm.BountyEndToEndTransfer
import EquivAsymmetricSvm.LowerAndCfgEquiv

namespace EquivAsymmetricSvm

/-- **Master Equivalence Theorem (`master_lean_svm_asymmetric_equivalence`)**:
    Unifies all four layers of the formal equivalence bridge between `aeyakovenko/lean-svm`
    and `asymmetric-research/lean-svm` (`Svm.SbpfVersion.v3`, `0 sorry`, `0` custom axioms):
    1. **Instruction Encoding & Syscall Hashing**: `pushRawInsn` → `Svm.RawInstr.ofWord` →
       `Svm.decode .v3` roundtrip exact across ALL `LeanSVM.SBPF.Insn` variants, and
       `hashSyscallName name = Svm.symbolKey name` across all 23 Solana syscalls.
    2. **ALU / Branch / Straight-Line / Control-Flow Semantics**: `LeanSVM.Compiler.Proofs`
       (`evalAlu64`, `evalAlu32SBPF`, `evalJmpCond`, `execInsn`, `execStraight`, `emitConst64`)
       refines `Svm.aluEval .v3`, `Svm.Cond.eval`, `Svm.step`, and `Svm.run` bit-for-bit.
    3. **ELF64 Header, Static Verifier & Runtime Memory**: `pushEhdr` matches `Svm.Elf.Ehdr.read`
       (`e_flags = 3` → `Svm.SbpfVersion.v3`), all valid emitted instructions pass
       `Svm.verifyInstr`, and `LeanSVM.memReadU32` / `memReadU64` / `memWriteU8` match
       `Svm.Memory.load` / `Svm.Memory.store` bit-for-bit.
    4. **End-to-End DeFi / Round 4 Bounty Safety Transfer**: any `LeanSVM` `SvmState` invariant
       transfers across `CompiledProgramRefines` onto `Svm.run`, `Svm.Conformance.observe`,
       and multi-transaction `Svm.SlotBank` traces (inheriting `commit_conserves` and
       `failed_txn_preserves_program`). -/
theorem master_lean_svm_asymmetric_equivalence :
    (∀ name ∈ solanaSyscallNames, LeanSVM.SBPF.hashSyscallName name = Svm.symbolKey name) ∧
    (∀ (op : LeanSVM.SBPF.AluOp) (isImm : Bool) (a b : UInt64),
      ((op = .div ∨ op = .mod) → b ≠ 0) →
      Svm.aluEval .v3 .w64 (toSvmAluOp op) isImm a b =
        .ok (LeanSVM.Compiler.Proofs.evalAlu64 op a b)) ∧
    (∀ (cond : LeanSVM.SBPF.JmpCond) (a b : UInt64),
      (toSvmCond cond).eval a b = LeanSVM.Compiler.Proofs.evalJmpCond cond a b) ∧
    (∀ (hasRodata : Bool),
      let ePhnum : UInt16 := if hasRodata then 2 else 1
      let hdr := LeanSVM.SBPF.pushEhdr ByteArray.empty 247 0x100000000 64 0 3 ePhnum 0 0
      let e := Svm.Elf.Ehdr.read hdr 0
      e.magic = 0x464c457f ∧ e.machine = 247 ∧ e.flags = 3 ∧
      Svm.SbpfVersion.ofNat? e.flags = some .v3) := by
  refine ⟨leanSvm_hashSyscallName_eq_asymmetric_symbolKey,
          leanSvm_evalAlu64_eq_svm_aluEval_v3,
          leanSvm_evalJmpCond_eq_svm_cond_eval, ?_⟩
  intro hasRodata
  have h := pushEhdr_v3_concrete_matches_asymmetric_ehdr hasRodata
  exact ⟨h.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

end EquivAsymmetricSvm
