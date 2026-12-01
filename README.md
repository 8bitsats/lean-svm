# `lean-svm` — Native Lean 4 → Solana sBPF v3 Optimizing Compiler Toolchain

> **⚠️ Educational & Research Purposes Only — Not Audited for Production Use**
>
> This software, compiler toolchain, formal proofs, and example programs are provided **strictly for educational and research purposes**. They have **not** undergone an independent third-party security audit and are **not** intended for production deployment or custody of real user funds. Formal proofs cover only the explicitly stated models and properties and do not guarantee the absence of bugs in unmodeled runtime boundaries, compiler passes, or downstream integrations. Use at your own risk — provided **"AS IS"** without warranty of any kind under the [Apache License 2.0](LICENSE).

`lean-svm` is a **native, zero-dependency Lean 4 to Solana SVM (sBPF) compiler toolchain** that compiles formally verified Lean 4 programs **directly from Lean's monomorphic LCNF IR into minimal Solana sBPF ELF64 (`.so`) bytecode** — with **zero heap allocations**, **no C runtime**, **no LLVM**, and **no external Lean dependencies**.

Write Solana on-chain programs in Lean 4, prove mathematical and state-model invariants (lamport conservation, constant-product $k' \ge k$, LTV solvency, monotonic Dutch price decay, overflow rejection) with zero `sorry` and zero user-defined axioms (see [Axiom Footprint & Trust Boundaries](#formal-proofs-axiom-footprint--trust-boundaries) below for exact `bv_decide` and TCB disclosures), and compile Lean 4 entrypoints directly to sBPF v3 binaries that **beat hand-rolled `#![no_std]` Rust (`rustc` + LLVM 22 `-O3`)** on `.so` object size and compete closely on Compute Units (CUs).

---

## Benchmarks (Verified on Real LiteSVM `0.18.2` / sBPF v3)

### Head-to-Head: `lean-svm` (Lean 4, sBPF v3) vs Hand-Rolled `#![no_std]` Rust (Solana `rustc 1.95` / LLVM 22 `-O3 -C lto=fat -C strip=symbols`)

All Rust baselines are zero-dependency `#![no_std]` raw-pointer programs (leaner than Anchor and Pinocchio), compiled with Solana platform-tools `v1.58`, and executed on identical transactions in `litesvm`.

| Program | LeanSVM `.so` | Rust `-O3` `.so` | Size Advantage | LeanSVM CUs | Rust `-O3` CUs | Heap |
|---|---:|---:|---:|---:|---:|---:|
| **Noop** | **352 B** | 1,136 B | **3.23× smaller** | **2 CU** | 2 CU | 0 B |
| **Counter** (init / inc / add, owner+size hardened) | **1,256 B** | 1,696 B | **1.35× smaller** | **45 / 50 / 52 CU** | 27 / 32 / 37 CU | 0 B |
| **Vault** (3 accs + owner+alias+32B eq + `sol_log_`) | **1,952 B** | 2,304 B | **1.18× smaller** | **195 CU** | 177 CU | 0 B |
| **DutchAuction** (Token-2022 NFT + Clock + CPI + pinned IDs) | **7,832 B** | 12,984 B | **1.66× smaller** | **3,367 / 4,743 CU** | 3,167 / 4,806 CU | 0 B |

### Full Formally Verified DeFi & NFT Protocol Suite (SPL Token + SPL Token-2022 on LiteSVM)

| Program | Instructions | `.text` | Stack | Heap | `.so` Size | LiteSVM CUs | Formal Lean 4 Proofs |
|---|---:|---:|---:|---:|---:|---|---|
| [`Examples.Noop`](Examples/Noop.lean) | 2 | 16 B | 0 B | 0 B | **352 B** | 2 | `noop_always_succeeds` |
| [`Examples.Counter`](Examples/Counter.lean) | 115 | 920 B | 0 B | 0 B | **1,256 B** | 45 / 50 / 52 | `counter_increment_adds_one`, `counter_increment_overflow_rejected`, `counter_rejects_wrong_owner` |
| [`Examples.Vault`](Examples/Vault.lean) | 181 | 1,448 B | 0 B | 0 B | **1,952 B** | 195 | `vault_transfer_conserves_lamports`, `vault_rejects_insufficient_funds` |
| [`Examples.HashCheck`](Examples/HashCheck.lean) | 100 | 800 B | 56 B | 0 B | **1,304 B** | 413 | — *(syscall demo; NIST SHA-256 vectors proved in [`LeanSVM/Sha256.lean`](LeanSVM/Sha256.lean))* |
| [`Examples.Amm`](Examples/Amm.lean) (SPL + Token-2022) | 1,350 | 10,800 B | 384 B | 0 B | **11,136 B** | init 292, addLiq 4,761, swap 4,761, remLiq 4,779 | `amm_swap_preserves_k`, `amm_swap_never_drains_reserve` |
| [`Examples.Lending`](Examples/Lending.lean) (SPL + Token-2022) | 1,414 | 11,312 B | 384 B | 0 B | **11,648 B** | init 463, dep 1,812, bor 3,569, liq 5,084, rep 3,443 | `lending_repay_monotone`, `lending_healthy_cannot_be_liquidated`, `lending_initObligation_zero_inits_dirty_mem` |
| [`Examples.DutchAuction`](Examples/DutchAuction.lean) (Token-2022 NFT) | 937 | 7,496 B | 384 B | 0 B | **7,832 B** | create 3,367, buyNow 4,743 | `dutchPrice_bounded`, `dutchPrice_monotone` |
| [`Examples.BondingCurve`](Examples/BondingCurve.lean) (Token-2022 Mint/Burn) | 991 | 7,928 B | 304 B | 0 B | **8,264 B** | init 227, buy 5,032, sell 3,837 | `curve_buy_preserves_k`, `curve_sell_bounded_by_reserve` |

*(Notes: (1) For CPI programs, ~1,200–4,200 CUs of the transaction total come from the SPL Token / Token-2022 / System Program CPI executions themselves; LeanSVM program compute overhead is typically ~100–400 CUs. (2) Most `Examples/*` theorems prove properties of standalone `Nat` math helpers or `SvmState` helper functions rather than end-to-end equivalence of the compiled `entrypoint` binary — see Trust Boundaries below.)*

---

## Compiler Architecture

```
Lean 4 Source (.lean) + Kernel-Checked Proofs (Prop)
   │
   ▼  Lean 4 Elaborator & Kernel (erases all proofs, types, universes)
Lean 4 Monomorphic LCNF (`Lean.Compiler.LCNF.monoExt`)
   │
   ▼  LeanSVM.Compiler.Lower
      • Zero-cost erasure of `SvmState` ghost tokens, `Unit`, `Prop`
      • Scalar Replacement of Aggregates (SROA) for structs & slices
      • Unboxed `SvmStep` / `Option` / `Bool` / enums (0 heap objects)
      • Join-point continuation inlining (O(N) code size)
      • Tail-recursive functions → zero-call CFG loops
      • Call-site-count smart auto-outlining into 1-CU sBPF `call` functions
      • Automatic stack argument-packing for `> 5`-arg outlined helpers (up to 12 scalar params)
      • Reusable per-function out-pointer & arg-pack stack slots + high-water-mark frame reuse
   │
   ▼  LeanSVM.Compiler.Optimize (fixed-point SSA pipeline)
      • Copy & constant block-parameter propagation
      • SSA unsigned interval range analysis (`VRange`: safe `ALU32 → ALU64` promotion, redundant low-bit mask elimination, range-proven comparison/branch folding)
      • Constant folding & power-of-2 strength reduction (`mul/div/mod` → `lsh/rsh/and`)
      • Immediate operand folding (`binImm`, `storeImm` → `stdw`/`stw`/`sth`/`stb`) and constant-length `sol_memset_` inline expansion (`≤ 5` stores / `≤ 40 B`)
      • Address-offset & direct `r10` stack load/store folding (`[r10 - off]`)
      • Compare-and-branch fusion & operand flipping (`1 <= r` → `r >= 1`)
      • Local pure-ALU CSE, load-CSE, store-to-load forwarding, DCE, and interprocedural dead-helper elimination (`removeDeadHelpers`)
      • Constant-return AND variable-return exit-block tail-merging (eliminates hot-path error spills!)
      • Balanced O(log2 N) binary-search switch dispatch (`switchDispatchPass`)
      • Formally verified constant-edge & dispatch jump threading (`jumpThreadPass`) with strict SSA unique-def & live-param safety guards
   │
   ▼  LeanSVM.Compiler.RegAlloc
      • Loop-aware RPO block ordering + natural loop 10× use weighting
      • SSA constant rematerialization (`Loc.imm`, zero register pressure / zero spills)
      • Exact iterative backward `liveIn`/`liveOut` CFG liveness
      • Coalescing linear-scan allocator over sBPF `r0..r9` (`r6..r9` callee-saved across calls)
      • Lifetime-verified spill-slot recycling (0 stack bytes when no spills or stack buffers)
   │
   ▼  LeanSVM.Compiler.Validate (formally verified Translation Validator)
      • Mandatory post-optimize strict-SSA unique-def + CFG/call-target/shift-immediate check (`checkProgramCFG`, `checkFuncSSA`)
      • Mandatory post-RegAlloc allocation & live-range interference certificate (`checkAllocCert`)
      • Mandatory post-Peephole sBPF v3 legality verifier (`checkSbpfProgram` — forbids `SUB64_IMM`/`SUB32_IMM`, verifies all jump/call/stack bounds)
      • Certifies frame bounds (`≤ 4096 B`), spill-slot disjointness from user `stackAlloc` buffers,
        `r5` scratch safety, callee-saved call preservation, and pairwise live-range non-interference
   │
   ▼  LeanSVM.Compiler.CodeGen + LeanSVM.SBPF.Peephole
      • Commutative 2-address operand swapping (1 insn instead of 3)
      • Cycle-safe parallel register/stack edge moves + zero-cost no-op edge elision
      • Basic-block register value tracking (`bbValueTrackPass` across constants & stack slots)
      • Branch-over-jump inversion, jump-to-exit forwarding, `mov+ldx` folding, `lddw` shrinking
   │
   ▼  LeanSVM.SBPF.ELF
      • Direct sBPF v3 ELF64 `.so` linker & serializer (`e_flags = 3`, static syscalls, 0 relocations)
      • Zero-copy contiguous RO sections (`Section::Borrowed`); dynamic tables omitted when unused
      • Pure, timestamp-free, bit-for-bit reproducible ELF emission (`compileEntrypoint_deterministic` + CI `cmp -s`/`sha256sum` verification)
```

---

## Project Layout

- [`LeanSVM/Types.lean`](LeanSVM/Types.lean) — Zero-copy `Ptr`, `AccountView`, `ByteSlice`, `Err`, and Solana ABI v1 offsets
- [`LeanSVM/Sha256.lean`](LeanSVM/Sha256.lean) — Pure, zero-dependency FIPS 180-4 SHA-256 with kernel-checked NIST test vectors (`""`, `"abc"`, 56B multi-block)
- [`LeanSVM/Runtime.lean`](LeanSVM/Runtime.lean) — Pure functional `SvmState` verification model + `@[noinline]` hardware/syscall intrinsics (exact `sol_memcmp_`, full 40B `sol_get_clock_sysvar`, byte-exact `sol_sha256`, and Agave write-protected `sol_invoke_signed_c` with built-in SPL Token / Token-2022 / System Program CPI handler + universal frame & mutation proofs)
- [`LeanSVM/Input.lean`](LeanSVM/Input.lean) — Demand-driven zero-copy account cursor, inline/auto-outlined 32-byte `pubkeyEq`/`pubkeyCopy`, checked arithmetic
- [`LeanSVM/Math.lean`](LeanSVM/Math.lean) — Overflow-safe 128-bit `mulDiv64` / `mulDiv64Ceil` (fast 64-bit path + shared 128-bit fallback) & Newton `isqrt64`, with kernel-checked exact 128-bit arithmetic + memory-frame specs (`mul128_split_exact`, `div128Loop_exact`, `mulDiv64_ok_spec`, `mulDiv64Ceil_ok_spec`)
- [`LeanSVM/CPI.lean`](LeanSVM/CPI.lean) — Zero-heap stack-allocated `sol_invoke_signed_c` CPIs for **SPL Token**, **SPL Token-2022** (`TransferChecked`, `MintTo`, `Burn`, `InitializeAccount3`), PDA signing, and `SystemProgram` (`Transfer`, PDA-signed `Allocate`, PDA-signed `Assign`), plus formally verified canonical program-ID pinning (`checkSystemProg`, `checkTokenProg`, `checkTokenOr2022Prog`) and dirty-memory zero-initialization (`zeroWords`, `zeroWords_exact`)
- [`LeanSVM/SBPF/`](LeanSVM/SBPF/) — Native sBPF v3 ISA encoder, Murmur3-32 hasher, disassembler, peephole & value-tracking optimizer, and ELF64 `.so` linker
- [`LeanSVM/Compiler/`](LeanSVM/Compiler/) — `IR`, `Lower`, `Optimize`, `RegAlloc`, **`Validate`**, `CodeGen`, `Driver`, **`Certify`**, **`Proofs`**, **`LowerProofs`**, **`ProgramRefinement`**, and **`CompileProofs`** (0 `sorry`, 0 user-defined axioms, zero external deps; see exact `bv_decide` footprint below)
- [`.agents/skills/svm-security-testing/SKILL.md`](.agents/skills/svm-security-testing/SKILL.md) — Reusable agent & developer security skill covering common SVM vulnerabilities (same-tx account revival, dirty-buffer init, owner/size/discriminator checks, spoofed `noop.so` CPIs, SPL/lamport self-transfer aliasing, share-pool inflation, and LiteSVM + `SvmState.mem` proof patterns)

---

## Formal Proofs, Axiom Footprint & Trust Boundaries

### Axiom Footprint (`#print axioms`)

Every theorem in this repository has **0 `sorry`** and **0 user-defined axioms**. However, some modules in core `LeanSVM/` use Lean 4's built-in `bv_decide` SAT-backed bitvector decision procedure, which introduces Lean's standard `Lean.ofReduceBool` / `Lean.trustCompiler` axioms:

| Layer / Modules | Axioms (`#print axioms`) | `bv_decide` Count |
|---|---|---:|
| `LeanSVM/Sha256.lean`, `LeanSVM/Compiler/{LowerProofs,ProgramRefinement,CompileProofs,Certify}.lean` | **Pure kernel only**: `[propext, Classical.choice, Quot.sound]` | **0** |
| **All of `equiv-asymmetric-svm/EquivAsymmetricSvm/*`** (10 modules) | **Pure kernel only**: `[propext, Classical.choice, Quot.sound]` | **0** |
| `LeanSVM/Compiler/Proofs.lean` (78), `LeanSVM/Runtime.lean` (52), `LeanSVM/CPI.lean` (15), `LeanSVM/Math.lean` (7), `Examples/{Lending,Vault}.lean` (4) | `[propext, Classical.choice, Quot.sound, Lean.ofReduceBool, Lean.trustCompiler]` | **156** |

### What Is Proved vs. What Remains in the TCB

1. **Certified Translation Validation (`Validate.lean`, `ProgramRefinement.lean`, `Certify.lean`) — Removes `RegAlloc` and `CodeGen` from the TCB:**
   - `Driver.compileEntrypoint` enforces `checkProgramCFG`, `checkAllocCert`, `validateProgramRefinement = true` (across entry + all helpers), and post-peephole `checkSbpfProgram` on every compiled program.
   - `compileEntrypointCertified` (`lake exe lean-svm build ... --certify` and `lake exe lean-svm certify`, verified **9/9** across all `Examples.*`) **skips unverified whole-pass `SBPF.peepholeOptimize`**, so the emitted `.so` binary is **bit-for-bit identical** to the pre-peephole instruction stream certified by `validateProgramRefinement` and `EquivAsymmetricSvm.checkProgramBytesLoaded`.
   - Default optimizing `lean-svm build` (without `--certify`) runs `SBPF.peepholeOptimize` after `validateProgramRefinement`, placing whole-pass `Peephole` inside the TCB in exchange for smaller/faster binaries.
   - *(Reproducibility, not semantic soundness: `compileEntrypoint_deterministic` in [`LeanSVM/Compiler/Certify.lean`](LeanSVM/Compiler/Certify.lean) proves the pipeline is pure and deterministic across debug/dump options, cross-checked via `cmp -s` + `sha256sum` in [`scripts/build-and-test.sh`](scripts/build-and-test.sh).)*

2. **Local IR, ISA, CodeGen, and Isolated Rewrite Proofs ([`LeanSVM/Compiler/Proofs.lean`](LeanSVM/Compiler/Proofs.lean)):**
   - **Important scope note**: Theorems about `Optimize.lean` and `Peephole.lean` in `Proofs.lean` prove **isolated local rewrites, algebraic identities, interval bounds, and DCE trap preservation** (`dceFilterStmts_preserves_sideEffect`, `dceFilterStmts_preserves_divMod`, `dceFilterStmts_preserves_load`) — they do **not** prove whole-pass semantic equivalence of `Optimize.optimizeFunc` or `SBPF.peepholeOptimize`.
   - **sBPF v3 ISA & Trap Semantics**: `pushEhdr_sbpf_v3_header_exact` (`e_flags = 3`), `pushRawInsn_roundtrip`, **`sbpf_opcodes_disjoint`** (pairwise distinctness across ALL emitted opcodes: ALU64/32 reg+imm, LDX/STX/ST_IMM, all 22 `jccReg`/`jccImm` conditional jumps, `NEG64 (0x87)`, `ja`, `call`, `lddw`, `exit`), `neg64_v3_sound`, `subImm_to_addImm_sound` & `subImm_minInt32_sound` (lowering all `.sub64`/`.sub32` immediates including `-2^31` to `ADD_IMM` while `execInsn` matches Agave `solana-sbpf` ≥ 0.23 V3 `dst - imm`), `execInsnChecked_divMod_zero_traps` & `execInsnChecked_ok_eq_execInsn`, `evalAlu32SBPF_fixup`, `checkSbpfProgram_forbids_subImm`, `checkProgramCFG_sound`, `checkFuncSSA_sound`, `checkAllocCert_stack_frame_sound`, `checkAllocCert_bridges_emitStmt_*`, `emitParallelLocMoves_*_sound`, `emitStmt_*_sound` (all straight-line IR statements), `mayFailCheck_sound` / `mayFailCheck_unknown_failSafe`, `VRange.*_sound`, `planMemsetStores_sound`, `removeDeadHelpers_sound`, and local peephole lemmas (`shrinkInsn_sound`, `peephole_*_sound`, `bbValueTrack_sound`).

3. **LCNF Scalar/SROA Primitives & Whole-Program CFG Refinement ([`LeanSVM/Compiler/LowerProofs.lean`](LeanSVM/Compiler/LowerProofs.lean), [`LeanSVM/Compiler/ProgramRefinement.lean`](LeanSVM/Compiler/ProgramRefinement.lean)):**
   - Formal small-step `SbfIR` operational semantics (`evalIRStmt`, `evalIRTerm`, `evalIRStep`, `evalIRSteps`, `evalIRProgBlocks`), `ValLayout`/SROA proofs, `tryLowerPrimitive_redArg_rejects_dropped_param`, scalar arithmetic lowering (`lowerBinScalar_sound`, `lowerNatAdd_sound` / `lowerNatMul_sound` checked unsigned 64-bit overflow trapping with `Err.arithmeticOverflow`, `lowerSaturatingSub_sound`, `lowerDivModScalar_64_sound` / `lowerDivModScalar_32_sound`, `lowerCmpScalar_sound`), general cycle-safe parallel-move soundness (`emitParallelLocMoves_sound`), spill-aware statement/diamond/prologue/call-arg refinement, and `validateProgramRefinement`.
   - **TCB boundary**: Meta-level LCNF lowering of arbitrary Lean 4 surface code (`Lower.lean`) is **not** end-to-end proved equivalent to Lean 4's operational semantics. (`Lower.lean` enforces compile-time rejection of `rawStackAlloc` inside inlined tail-recursive loops to match `Runtime.rawStackAlloc`'s disjoint-buffer model.)

4. **Deep-Embedded `SolanaProg` Toy DSL Frontend ([`LeanSVM/Compiler/CompileProofs.lean`](LeanSVM/Compiler/CompileProofs.lean)):**
   - Proves full operational refinement (`compileSolanaFunc_sound`, `compileSolanaProg_refines_evalIRProg`, `SolanaStmt.dispatch_wf`) for a **deep-embedded structured imperative DSL (`SolanaProg`)** — distinct from the production meta-level LCNF lowering pass `Lower.lean`!

5. **Runtime Model Abstractions ([`LeanSVM/Runtime.lean`](LeanSVM/Runtime.lean), [`LeanSVM/CPI.lean`](LeanSVM/CPI.lean), [`LeanSVM/Math.lean`](LeanSVM/Math.lean)):**
   - `sysMemcpy` traps on overlapping `[dst, dst+len)` / `[src, src+len)` (`sysMemcpy_overlap_traps`, matching Agave `sol_memcpy_` `CopyOverlapping`).
   - `defaultCpiHandler` models System Program (`Transfer`, `Allocate`, `Assign`) and SPL Token / Token-2022 (`TransferChecked`, `MintTo`, `Burn`, `InitializeAccount3`) privilege and arithmetic checks, but **abstracts away** SPL account-owner / mint-match / decimals-match / frozen / delegate / Token-2022 extension (`TransferFee`, `TransferHook`, etc.) checks; `cpiSignedBySeedsLoop` checks SHA-256 PDA derivation without ed25519 off-curve decompression.

- [`Examples/`](Examples/) — 8 Solana example programs (`Noop`, `Counter`, `Vault`, `HashCheck`, `Amm`, `Lending`, `DutchAuction`, `BondingCurve`) + `CompilerRegression`
- [`svm-runner/`](svm-runner/) — Minimal-dependency LiteSVM (`0.18.2` / Agave `4.x`, sBPF v3) end-to-end test & Rust comparison benchmark runner
- [`benchmarks/`](benchmarks/) — Zero-dep `#![no_std]` hand-rolled Rust baseline programs

---

## Quick Start

```bash
# 1. Build SDK, compiler, and verify all Lean 4 formal proofs
lake build

# 2. Compile any Lean 4 entrypoint directly to a Solana sBPF v3 .so binary
lake exe lean-svm build Examples.Amm Examples.Amm.entrypoint -o build/amm.so

# Certified build (skips unverified whole-pass peephole so shipped .so == certified pre-peephole ELF):
lake exe lean-svm build Examples.Amm Examples.Amm.entrypoint -o build/amm.cert.so --certify
lake exe lean-svm certify Examples.Amm Examples.Amm.entrypoint

# Optional flags:
#   --certify      Emit exact certified pre-peephole ELF (skips unverified peephole)
#   --dump-ir      Print raw and optimized SbfIR
#   --dump-asm     Print generated sBPF v3 assembly

# 3. Run full build + compile + LiteSVM verification & head-to-head Rust benchmarks
./scripts/build-and-test.sh
```

---

## Consensus Equivalence to `asymmetric-research/lean-svm` (`equiv-asymmetric-svm/`)

To keep core `lean-svm` strictly zero-dependency, the machine-checked equivalence suite against [`asymmetric-research/lean-svm`](https://github.com/asymmetric-research/lean-svm) (rev `61170a60b7ce`, Firedancer/Agave consensus sBPF v3 + SVM runtime specification) lives in the standalone sub-package [`equiv-asymmetric-svm/`](equiv-asymmetric-svm/) (**0 `sorry`, 0 `bv_decide`, strictly `[propext, Classical.choice, Quot.sound]`**):

- [`EquivAsymmetricSvm/SbpfV3EncodingEquiv.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/SbpfV3EncodingEquiv.lean) — bit-exact `pushRawInsn` → `Svm.RawInstr.ofWord` → `Svm.decode .v3` roundtrip across all `LeanSVM.SBPF.Insn` variants, plus exact Murmur3-32 syscall hash equality (`hashSyscallName = Svm.symbolKey`) across all 23 Solana syscalls.
- [`EquivAsymmetricSvm/CompilerSemEquiv.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/CompilerSemEquiv.lean) — bridges `LeanSVM.Compiler.Proofs` (`evalAlu64`, `evalAlu32SBPF`, trap-aware `evalAlu64Checked`/`evalAlu32SBPFChecked` via `leanSvm_evalAluChecked_eq_svm_aluEval_v3`, `evalJmpCond`, `execInsn`, `execStraight`, `emitConst64`) and control-flow instructions (`ja`, `jccReg`, `jccImm`, `callSyscall`, `exit`) to `Svm.aluEval .v3`, `Svm.Cond.eval`, `Svm.step`, and `Svm.run`, using non-vacuous PC-indexed `SafeStraightSeqLoaded` (witnessed by `execStraight_refines_svmStepN_v3_nonvacuous`).
- [`EquivAsymmetricSvm/RuntimeAndElfEquiv.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/RuntimeAndElfEquiv.lean) — `pushEhdr` ↔ `Svm.Elf.Ehdr.read` (`v3` / SIMD-0189), static verifier acceptance under `Svm.verifyInstr` across valid emitted sBPF v3 instructions, and bit-exact `LeanSVM` ↔ `Svm.Memory` load/store agreement.
- [`EquivAsymmetricSvm/BountyEndToEndTransfer.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/BountyEndToEndTransfer.lean) — conditional transfer lemmas: (a) partial correctness (`Svm.run = .exit`) transferring `SvmState` invariants under `CompiledProgramRefines`, and (b) multi-tx `Svm.SlotBank` induction (`round4_compiled_bounty_inductive_impossibility`) discharging failed-tx rollbacks via `Svm.SlotBank.failed_txn_preserves_program` while taking `hOkPres` (successful `Svm.executeTxn` + `commit` preservation) as an explicit hypothesis.
- [`EquivAsymmetricSvm/LowerAndCfgEquiv.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/LowerAndCfgEquiv.lean) & [`EquivAsymmetricSvm/FullProgramEquiv.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/FullProgramEquiv.lean) — interprocedural, spill-aware, syscall/CPI-aware (`env → env'`), and `callLocal`-aware (4096 B call frames, callee-saved `r6..r9`) backend refinement onto `Svm.run` / `Svm.Conformance.observe` under non-vacuous PC-indexed `ProgramLoadedFull` (witnessed by `lowered_program_refines_nonvacuous`).
- [`EquivAsymmetricSvm/SolanaMToIrEquiv.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/SolanaMToIrEquiv.lean), [`EquivAsymmetricSvm/StaticBytecodeEquiv.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/StaticBytecodeEquiv.lean), & [`EquivAsymmetricSvm/StaticProgramEquiv.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/StaticProgramEquiv.lean) — static PC-indexed ELF bytecode contract (`ProgramBytesLoaded`), kernel-proved checker (`checkProgramBytesLoaded_sound`), and partial-correctness refinement (`Svm.run = .exit`) for the deep-embedded `SolanaProg` DSL under `WellFormedSvmMem` (`vasAdjust = false`, `input.size ≤ 1`) and `TraceSpillSafe`.
- [`EquivAsymmetricSvm/PercolatorEndToEnd.lean`](equiv-asymmetric-svm/EquivAsymmetricSvm/PercolatorEndToEnd.lean) — concrete kernel-checked partial-correctness proof (`vault_elf_verified_end_to_end`) compiling the deep-embedded `SolanaProg` example `vaultTransferProg` (64-bit loads/stores, auth & overdraft checks, `callLocal` helper, bounded `whileLoop`, static `syscall`) through `SBPF.emitElf` → `Svm.Elf.load` → `Svm.verify = .ok ()` → `ProgramBytesLoaded`, plus the paired conditional transfer wrapper `percolator_round4_static_elf_bounty_transfer` (two independent conjuncts: single-tx `SolanaProg` partial correctness and `hBankOkPres`-conditional multi-tx `Svm.SlotBank` induction).

### Explicit Remaining Trust Boundaries

1. **Meta-Level Lean 4 LCNF Lowering (`Lower.lean`)**: Arbitrary Lean 4 surface syntax is lowered to `SbfIR` by `Lower.lean` (not end-to-end proved; only the separate deep-embedded `SolanaProg` DSL in `CompileProofs.lean` and scalar/SROA primitives in `LowerProofs.lean` are kernel-proved).
2. **Whole-Pass `Optimize.lean` Equivalence**: Individual local rules and DCE trap preservation are proved in `Proofs.lean`; whole-program translation validation (`validateProgramRefinement`) checks the *post-optimization* `SbfIR` and removes `RegAlloc`/`CodeGen` from the TCB, leaving `Optimize.lean` itself in the TCB.
3. **Whole-Pass `SBPF.peepholeOptimize` Equivalence**: Individual peephole rules are proved in `Proofs.lean`. Use `--certify` (`compileEntrypointCertified`) to skip unverified whole-pass peephole and ship the exact certified pre-peephole ELF; default optimizing builds keep `Peephole.lean` in the TCB.
4. **Partial Correctness & `SlotBank` Wiring**: `StaticProgramEquiv` / `vault_elf_verified_end_to_end` prove partial correctness (`Svm.run = .exit`, i.e., if execution halts without faulting/OOG, the output and memory match the spec) under `WellFormedSvmMem` (`vasAdjust = false`, `input.size ≤ 1`); `Svm.SlotBank` multi-tx induction assumes `hOkPres` because `Svm.executeTxn` is not yet wired to `Svm.run` for arbitrary ELFs.
5. **External Solana Runtime & Consensus**: Real Agave/Firedancer runtime, host syscalls, SPL Token/Token-2022 extensions, and consensus rules outside `asymmetric-research/lean-svm` remain external to the Lean model.

```bash
cd equiv-asymmetric-svm && lake build
```

---

## License & Disclaimer

Licensed under the [Apache License, Version 2.0](LICENSE).

This repository is experimental and provided **for educational and research purposes only**. Do not deploy compiled binaries or example programs to mainnet with real funds without thorough independent auditing and end-to-end verification.
