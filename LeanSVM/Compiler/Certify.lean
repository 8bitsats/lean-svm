/-
  LeanSVM.Compiler.Certify
  Certified end-to-end compilation driver wiring `LeanSVM.Compiler.Driver` directly to the
  formally verified whole-program translation validator `ProgramRefinement.validateProgramRefinement`.

  Downstream projects (e.g., `percolator-lean`) can call `compileEntrypointCertified` or run
  `lake exe lean-svm build <Mod> <Decl> -o <out.so> --certify` (or `lake exe lean-svm certify`)
  to enforce `validateProgramRefinement = true` at compile time and obtain the exact certified
  `(optProg, entryCert, helperCerts, prePeepholeInsns, prePeepholeElf)` artifacts for
  `EquivAsymmetricSvm.checkProgramBytesLoaded` + `Svm.Elf.load` + `Svm.verify`.
-/
import Lean
import LeanSVM.Compiler.Driver
import LeanSVM.Compiler.ProgramRefinement

namespace LeanSVM.Compiler

open Lean
open LeanSVM.Compiler.ProgramRefinement

/-- Result of certified compilation: extends `CompileResult` with the exact post-optimization
    `SbfIR.Program`, register-allocation & liveness certificates (`FuncCert`), pre-peephole sBPF v3
    instructions, and pre-peephole sBPF v3 ELF bytes validated by `validateProgramRefinement`. -/
structure CertifiedCompileResult extends CompileResult where
  optProg          : Program
  entryCert        : FuncCert
  helperCerts      : List FuncCert
  prePeepholeInsns : Array SBPF.Insn
  prePeepholeElf   : ByteArray
  refinementValid  : Bool := true

/-- Compile a Lean 4 Solana entrypoint and enforce the formally verified whole-program refinement
    certificate (`ProgramRefinement.validateProgramRefinement = true`) before emitting ELF64 `.so`. -/
def compileEntrypointCertified (env : Environment) (entryName : Name) (opts : CompileOptions := {}) :
    Except String CertifiedCompileResult := do
  -- Stage 1: LCNF Mono → SbfIR
  let prog ← lowerEntrypoint env entryName
  let rawIrDump :=
    if opts.dumpIR then
      String.intercalate "\n\n" ((prog.entry :: prog.helpers.toList).map formatFunc)
    else ""

  -- Stage 2: Aggressive SSA IR Optimization + Interprocedural Dead Helper Elimination
  let optEntry := optimizeFunc prog.entry
  let optHelpers := prog.helpers.map optimizeFunc
  let optProg : Program := removeDeadHelpers { entry := optEntry, helpers := optHelpers, rodata := prog.rodata }
  let optIrDump :=
    if opts.dumpIR then
      String.intercalate "\n\n" ((optProg.entry :: optProg.helpers.toList).map formatFunc)
    else ""

  -- Stage 3: Certified Translation Validation (`validateProgramCFG` + `validateProgramRefinement`)
  validateProgramCFG optProg
  let entryCert := buildFuncCert optProg.entry
  validateFuncAlloc optProg.entry entryCert.alloc
  let helperCerts := optProg.helpers.toList.map buildFuncCert
  for (hc, hf) in List.zip helperCerts optProg.helpers.toList do
    validateFuncAlloc hf hc.alloc

  let refinementValid := validateProgramRefinement optProg entryCert helperCerts
  if !refinementValid then
    throw s!"[lean-svm] Whole-program refinement validation failed for {entryName} (validateProgramRefinement = false)"

  -- Stage 3b: Pre-peephole sBPF v3 CodeGen (directly covered by `StaticProgramEquiv`)
  let mut allInsns := generateFuncCodeWithAlloc optProg.entry entryCert.alloc
  let mut maxStack := entryCert.alloc.totalStackBytes
  let mut totalSpills := entryCert.alloc.spillCount
  for (hc, hf) in List.zip helperCerts optProg.helpers.toList do
    allInsns := allInsns ++ generateFuncCodeWithAlloc hf hc.alloc
    maxStack := max maxStack hc.alloc.totalStackBytes
    totalSpills := totalSpills + hc.alloc.spillCount
  let (prePeepholeElf, _) ← SBPF.emitElf allInsns optProg.rodata

  -- Stage 4: Peephole Optimization + sBPF v3 Legality Verification + Shipping ELF64 `.so`
  let insns := SBPF.peepholeOptimize allInsns
  validateSbpfProgram entryName.toString insns
  let helperCount := optProg.helpers.size
  let asmDump := if opts.dumpAsm then SBPF.formatProgram insns else ""
  let (elfBytes, assembled) ← SBPF.emitElf insns optProg.rodata

  return {
    entryName        := entryName.toString
    elfBytes         := elfBytes
    insns            := insns
    insnCount        := assembled.insnCount
    textBytes        := assembled.bytes.size
    rodataBytes      := optProg.rodata.size
    stackBytes       := maxStack
    spillCount       := totalSpills
    helperCount      := helperCount
    heapBytes        := 0
    elfSize          := elfBytes.size
    rawIrDump        := rawIrDump
    optIrDump        := optIrDump
    asmDump          := asmDump
    optProg          := optProg
    entryCert        := entryCert
    helperCerts      := helperCerts
    prePeepholeInsns := allInsns
    prePeepholeElf   := prePeepholeElf
    refinementValid  := refinementValid
  }

def CertifiedCompileResult.formatCertStats (r : CertifiedCompileResult) : String :=
  r.toCompileResult.formatStats ++
  s!"\n  refinement   : CERTIFIED (validateProgramRefinement = {r.refinementValid}, pre-peephole ELF = {r.prePeepholeElf.size} B)"

end LeanSVM.Compiler
