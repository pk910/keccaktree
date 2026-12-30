# Verification status (2026-12-28, library at main 072a0cf)

What is proved about the libraries shipped in `lib/`, what is not, and where the evidence is.
The state of the first proofs (src/ at 2ecd734, November) is kept in `STATUS_2ecd734.md`; the
theorem statement, the proof method and the trust base are described there and in `lean/README.md`
and are unchanged unless listed under "Trusted files changed" below.

## In progress (2026-12-28): closing Windows, avx2_hybrid and the keccak320 assembly kernels

**Read this first: the tables below describe the tree at tag `proved-linux-keccak256` (d14067f).** Since commit
dd01616 the machine models are extended (one frozen round for all three instruction sets) so that every
shipped object imports: 15 new x86 instruction forms (Win64 frames, avx2_hybrid, keccak320 vector forms; a
`.bss` region), AArch64 `LReg.dh` and `stur`/`ldur`/`st1`/`ld1`, RISC-V `vlsseg`/`vssseg` and the e8 `vsetvli`
(with a choice model `RiscvChoiceB` for every vl the specification allows). Every new form has a differential
test (hardware, qemu, Intel SDE); not testable: e8 `vl` that is not a multiple of 8 (qemu always grants the
minimum). Details: `lean/.work/*/MODEL.md` of the three build machines, to be moved into `notes/`.

Consequence: **every keccak256 kernel proof is being rebuilt on the extended models** (three build VMs, one
per instruction set). Until those rebuilds are attested again, the keccak256 rows below are proved for the
models at d14067f, not for the models in the tree.

| item | state |
|---|---|
| programs | 84 imported, all exact (`import_lib.py check`): 26 keccak256 + avx2_hybrid, 27 keccak320 twins, and the 30 objects of `lib/windows_amd64` (COFF) |
| **x86-64 keccak256 (linux), rebuilt on the extended model** | all 14 kernels ✅ every count and in place, every theorem clean: x86_x1, avx2_x2, avx512vl_x4, avx512vl_x4d, avx2_x4, avx512_x8, avx512_x8d, avx2_x5, avx2_x6, avx2_x8 (VM3; `results/attestation/head/x86_vm3/out_<Dir>.txt`), avx512_x9, avx512_x9d, avx2_x9, avx2_x10 (VM2; `x86_vm2/out_Head_<k>.txt`; proof files byte-identical to the committed ones). **Tables ✅**: `X86Lib.lib_x86_all`, `X86LibInPlace.lib_inplace_x86_all` and the 15-kernel table with avx2_hybrid `lib_x86_all3` (`Kernels/X86Lib3.lean`), 50296 certificates each; `out_Head_x86.txt`: 60 theorems, all clean (built on VM3; table and kernel sources equal to the VM's by sha256; not rebuilt on the local machine) |
| keccak320 statement layer (`Asm/K320/*`, `lean/mk_k320.py`) | done; literal 80-byte / 40-byte analogues of the keccak256 definitions |
| **AArch64 keccak256, rebuilt on the extended models** | ✅ complete (VM1): all 8 kernels every count and in place, `ArmLib`, `ArmLibInPlace`; 42 theorems clean with the same certificate counts as before the model change (`out_Head_arm.txt`); all 34 generated dirs equal `results/gen_sha256.txt` |
| **AArch64 keccak320 — all kernels** | ✅ all 8 kernels every count and in place, and the tables `K320.ArmLib.lib_arm_all`, `K320.ArmLibInPlace.lib_inplace_arm_all` (9009 certificates) (VM1; `out_Head_arm_k320_*.txt`; sources equal by sha256 to what the VM built; scalar_x1 and sha3_x2 also rebuilt on the local machine) |
| **RISC-V keccak256, rebuilt on the extended models** | ✅ complete (VM2): 2,454 modules, 0 failures; 72 kernel + 14 table theorems clean, certificate counts equal to the recorded ones (`out_Head_rv.txt`, `out_Head_rvlib.txt`); all 66 generated dirs equal `results/gen_sha256.txt` |
| **RISC-V keccak320 — all kernels** | ✅ proved (VM2; axioms in `results/attestation/head/out_Head_k320_*.txt`, sources equal by sha256 to what the VM built; statement audit `notes/k320_riscv_audit.md`): rv64_x1, zbb_x1 every count, any alignment, in place; rvv and rvv_zvkb at VLEN 128/256/512: aligned for any legal e64 vl choice, misaligned over `Riscv.isaChB` for every legal e64 and e8 choice, in place; tables `K320.RvLib`, `RvLibU`, `RvLibUV`, `RvLibInPlace` (14 theorems). Not re-built on the local machine; e8 `vl` not a multiple of 8 is not differentially testable under qemu |
| x86-64 keccak320 (linux) | ✅ x86_x1, avx2_x2, avx2_x4, avx512vl_x4, avx512vl_x4d, avx512_x8, avx512_x8d, avx512_x9, avx512_x9d, avx2_x5, avx2_x6, avx2_x8 (VM1; `x86_vm1/`) every count and in place, and the avx2_hybrid twin (VM3; `x86_vm3/{out_K320,v3c_out_K320,kern_out_k320}_*.txt`). Running: avx2_x9, avx2_x10 (VM2). Then the table. Statement files `Asm/K320/{LibAlias,LibShapesX86}.lean`, audit `notes/win_k320_x86_audit.md` |
| avx2_hybrid (linux, keccak256) | ✅ **proved** on the extended x86 model (`Kernels/Avx2Hybrid/Lib.lean`: any count, any table contents, any `rdpid`/`cpuid` result → tail call to avx2_x8 or avx2_x6 from that kernel's entry state, nothing written to input or output); `Dispatch.hash_x86` now uses its library theorem instead of an assumption (table shape `x86Shape3`, `Asm/LibShapes3.lean`); axioms `results/attestation/head/out_Head_hybrid.txt`. The 15-kernel table `lib_x86_all3` is built (see the x86 row) |
| Windows (`lib/windows_amd64`), keccak256 | ✅ 13 of 14 kernels every count and in place plus the hybrid stub, for the Win64 convention (`Asm/LibWin64.lean`: out `rcx`, in `rdx`, count `r8`; audit `notes/win_k320_x86_audit.md`): x86_x1, avx2_x2, avx2_x4, avx2_x5, avx2_x6, avx2_x8, avx2_x9, avx512vl_x4, avx512vl_x4d, avx512_x8, avx512_x8d, avx512_x9, avx512_x9d (VM3; `x86_vm3/*win*`, `*Win*`). Running: avx2_x10 (VM2). Then the Windows table. The theorems do not state that callee-saved registers (`rsi`, `rdi`, `xmm6`–`xmm15`) are restored; that is only tested by model execution (`Tools/Callee.lean`) |
| Windows (`lib/windows_amd64`), keccak320 | ✅ 12 of 14 kernels every count and in place: x86_x1, avx2_x2, avx2_x4, avx2_x5, avx2_x6, avx2_x8, avx2_x9 (VM3), avx512vl_x4, avx512vl_x4d, avx512_x8, avx512_x8d, avx512_x9 (VM1; `x86_vm1/out_wk320_*.txt`, `out_WinK320_X86X1.txt`), plus the hybrid stub (VM3). Statement layer `Asm/K320/LibWin64.lean` = `Asm/K320/LibX86.lean` with the Win64 registers (generated by `mk_win_k320.py`; audits `notes/win_k320_x86_audit.md`, `notes/win_k320_audit_vm1.md`; builds on the local machine). Running (VM1): avx512_x9, then avx512_x9d. Starting (VM3): avx2_x9, avx2_x10. Then the table. A generator bug found on the way (`find_plan.py` used 4 digest words for `win_k320_*`; the false lemma was rejected by `bv_decide`) is fixed; it affected no other family |
| independent `leanchecker` replay of the x86 tree at d14067f | partial (VM3): 2645 of 4068 modules accepted, 0 rejected |

## What the proofs are about

The Lean programs are imported from the shipped archives: `lean/import_lib.py` extracts each kernel
object from `lib/<platform>/libkeccaktree.a` and `asm2lean.py` translates it. `results/objects.txt`
records the sha256 of every archive and object, and CI runs `python3 lean/import_lib.py check`, which
fails unless every `Program.lean` is the exact translation of the object in `lib/`. `lib/` itself is
the byte-identical CI build of `src/` in the pinned build image (`lib/README.md`).

## Proved (keccak256)

Every row was built and its `#print axioms` output produced by Lean 4.35.0 in this run
(`results/attestation/head/`, 261 theorem lines, all clean: only `propext`, `Classical.choice`,
`Quot.sound` and bv_decide certificates, no `sorryAx`). `results/manifest.txt` lists 214 theorems,
all "checked here"; nothing is carried over from the first attestation.

| ISA | kernels | every count | in place |
|---|---|---|---|
| portable | `keccak256_generic.c`, `keccak256_1_generic.go` | ✅ | n/a |
| x86-64 | x86_x1, avx2_x2, avx2_x4, avx2_x5, avx2_x6, avx2_x8, avx2_x9, avx2_x10, avx512vl_x4, avx512vl_x4d, avx512_x8, avx512_x8d, avx512_x9, avx512_x9d | ✅ | ✅ |
| x86-64 | tables `X86Lib.lib_x86_all`, `X86LibInPlace.lib_inplace_x86_all` (14 kernels, 50296 certificates each) | ✅ | ✅ |
| AArch64 | scalar_x1, sha3_x2, neon_x2, neon_x3, sha3_x3, sha3_x3r, sha3_x3u, sha3_x3s | ✅ | ✅ |
| AArch64 | tables `ArmLib`, `ArmLibInPlace` (8 kernels) | ✅ | ✅ |
| RISC-V | rv64_x1, zbb_x1; rvv, rvv_zvkb at VLEN 128 / 256 / 512 | ✅, also misaligned | ✅ |
| RISC-V | tables `RvLib`, `RvLibU`, `RvLibUV`, `RvLibInPlace` | ✅ | ✅ |
| dispatch | `Dispatch.lean`: the static selection of `keccaktree.c` picks only kernels (and tail-call targets) the reported CPU supports | ✅ | n/a |

Also proved: keccak320 (SHAKE256, 40 bytes) for the **portable C and Go kernels** (`Spec320.lean`,
`Proof320.lean`).

The "every threshold value" variants of avx2_x4 / avx2_x10 are gone with the runtime thresholds.

## Not proved

| what | state |
|---|---|
| `lib/windows_amd64` | **not covered.** Every kernel has a Win64 entry frame (arguments in `rcx`/`rdx`/`r8`, saved `rsi`/`rdi`/`xmm6`–`xmm15`) that is not in the Linux object; the x86 model lacks two things those frames do (xmm restores after `vzeroupper`, the stack probe). The batch routines are the same instructions. |
| `avx2_hybrid` | **not imported, not verified.** Needs `rdpid`, `cpuid` and a writable table in the x86 model. `Dispatch.lean` treats it as a call of avx2_x8 or avx2_x6. |
| keccak320 assembly kernels | **not imported.** A second object per kernel; 22 of 26 use instruction forms the models lack, and the library statement is fixed to 64-byte nodes. |
| `lib/darwin_arm64` | not imported (Mach-O). `import_lib.py check-darwin` shows all eight kernels have the same instruction words and relocation targets as `linux_arm64`; the container is not parsed. |
| RVV with VLEN ≥ 1024; misaligned buffers on x86-64 / AArch64 | as before |
| `leanchecker` replay | not redone for this tree; the November replay applies to the first proofs only. |

The first three need the frozen instruction models extended, which rebuilds every proof of that
instruction set; `notes/head.md` recommends collecting the additions and rebuilding once.

## Trusted files changed since the first proofs

* `lean/asm2lean.py`: the landing pad at a kernel's entry symbol (`bti c`; `endbr64` if present) is
  dropped and the program starts after it; a branch into it, or a pad anywhere else, fails the
  translation. COFF relocations are read (unused by the Linux imports).
* `lean/Keccaktree/Dispatch.lean`: rewritten for the static decision trees; no calibration oracle,
  no thresholds.
* New: `Asm/LibShapes.lean` (tail-call shapes of the shipped library), `Spec320.lean`.
* Unchanged: `Spec.lean`, `Asm/Library.lean`, `Lib*.lean`, `Machine.lean`, `Exec.lean`, the
  instruction semantics (`X86.lean`, `Arm.lean`, `Riscv.lean`).

## Where it was built

Core, portable proofs, dispatch, AArch64 and avx2_x4 on one 32-core machine; RISC-V, the other 13 x86
kernels and the x86 tables on three rented build VMs, whose sources were compared with this branch by
sha256 and whose axiom outputs are the files in `results/attestation/head/`. Generated segment
directories regenerate byte-identically to `results/gen_sha256.txt`, except x86_x1 and avx2_x6
(generator-added or proof-text lines only) and the avx512_x9 / x9d bodies, which reproduce with the
opt-in `WINDOW_ALL` / `PLAN_FILE` gates of `x86_all.py`. Details: `notes/head.md`.

To re-check one kernel: `lean/reprove.sh <kernel>`.
