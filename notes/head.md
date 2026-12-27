# Bringing the proofs to main (Docker-built `lib/`, main 072a0cf)

Branch `lean-verification-head` = `lean-verification` (proofs of src/ at 2ecd734) + main.

## What changed in the library since the proofs
* PR #18: static kernel selection (no timing), the AVX2 runtime thresholds (`.data` words of avx2_x4 /
  avx2_x10) removed; CET (`endbr64` under `__CET__`) and BTI (`bti c`) landing pads at every entry.
* PR #19 x86_x1 fallback, #20 keccak320 twins of every kernel, #21 SHAKE domain byte for keccak320,
  #23 selection by core class, sha3_x3u / sha3_x3s, avx2_x9 tail policy, avx2_hybrid.
* PR #24: `lib/` is built in a pinned Docker image (Debian gcc 14.2, binutils 2.44; no `-fcf-protection`,
  so the x86 objects have **no** `endbr64`; the AArch64 ones have `bti c`, which is in the source).

## The import now starts from `lib/`
`lean/import_lib.py` (`import`, `check`, `manifest`, `check-darwin`): objects come from
`ar x lib/<platform>/libkeccaktree.a`; `results/objects.txt` records the archive and object sha256 and
the class of every `Program.lean` (`exact` for all 26 programs at 072a0cf).  CI runs `check`
(`.github/workflows/lean.yml`).  `lean/reprove.sh <kernel> [P]` re-imports and re-proves one kernel.

`asm2lean.py` change (trusted): the landing pad at the entry symbol (`bti c`; `endbr64` if a build has
it) is dropped and the Lean program starts at the next instruction.  It is a hint NOP for every piece of
state the models have; a branch into it, or a landing pad anywhere else, makes the translation fail.
Modelling it as `.nop` instead would shift every instruction index of the frame by one (all generator
plans and the committed glue of every kernel).

## Findings
* Against the **Docker-built** libraries every program is `exact`: the 13 unchanged x86 kernels, the 4
  RISC-V ones, and the re-imported ones.  (Against the Ubuntu-built libraries of ad1c249 the x86 objects
  had `endbr64` at the entry, the six AArch64 programs of the first proofs differed in padding nops
  after the code, and rvv / rvv_zvkb lacked one trailing padding nop.)
* The six AArch64 programs of the first proofs differ from the shipped objects in padding after the
  code (the `bti c` moves the alignment): they were re-imported (instruction indices of the code are
  unchanged) and **all six proofs were rebuilt**; the generated segments regenerate byte-identically
  (`results/gen_sha256.txt`).
* `lib/darwin_arm64` (Mach-O, clang): the same instruction words and relocation targets as
  `lib/linux_arm64` for all eight kernels (`import_lib.py check-darwin`), so the AArch64 programs are the
  darwin code too.  Not covered there: the Mach-O container itself is not parsed by `asm2lean.py`.
* `lib/windows_amd64` (COFF, Win64 ABI): **not covered.**  Every kernel has a different frame: `rsi`/`rdi`
  and `xmm6`–`xmm15` saved and restored (20 `vmovdqu`, x86_x1: `push`/`pop`), the arguments moved from
  `rcx`/`rdx`/`r8`, the constants in `.rdata`, other padding; 22–141 instructions per kernel are not in
  the Linux object.  The batch routines are the same instructions.  It needs its own import (COFF
  relocations in `asm2lean.py`), an `EntryWin64` calling convention next to `LibX86.Entry`, and a proof
  of every frame.
* `avx2_hybrid` (linux and windows): `rdpid`, `cpuid`, byte loads/stores of a writable table.  None of
  this is in `Asm/X86.lean`; adding it changes the frozen x86 model (every x86 proof would be rebuilt).
  Not imported, not verified; `Dispatch.lean` treats it as a call of avx2_x8 or avx2_x6.
* keccak320: the portable C and Go kernels are proved (`Proof320.lean`); the assembly twins are not
  imported.  They are a second object per kernel (other loads, stores, round 0 and frame offsets), i.e.
  one more program and proof per kernel with a 80-byte-node `Entry`/`Digest`.

## New / changed
* `Asm/LibShapes.lean` (new): `x86Shape2`, `armShape2`, `lib_x86_2`, `lib_arm_2`.  `LibTable.lean` is
  untouched (every AArch64 and RISC-V kernel imports it).
* `Dispatch.lean` rewritten (static decision trees; `Impl.hybrid`).
* AArch64: sha3_x3s (template `arm_x3`), sha3_x3u (`templates/arm_x3u.py`, `X3U` in
  `gen_inplace_arm.py`: the pair tail `cmp x2, #2; b.ne; b sha3_x2; b scalar_x1`), `Kernels/ArmFlags2.lean`.
* x86: avx2_x4 / x9 / x10 re-analysed and regenerated (`x86_all.py`, `x86_glue.py` read the shapes from
  `LibShapes.lean`); `AllV` / `LibV` / `InPlaceAllV` (every threshold value) deleted with the thresholds.
* `Spec320.lean`, `Spec320Vectors.lean`, `Generic320.lean`, `Proof320.lean`; `check_tables.py` extended.

## Build machine
One 32-core box, no earlier olean tree (the first proofs were built elsewhere).  Lean 4.35.0 via elan.
Caps: `systemd-run --user --scope -p MemoryMax=…` per chain; `.c` outputs of the generated modules are
truncated as the builds go (no importer reads them).  Only the modules named in `results/STATUS.md`
under "checked in this run" were elaborated here; the rest is carried over from the attestation of
the first proofs, whose programs are byte-identical to today's.

## Windows import: what is in the way (probe, 2026-12-26)
`asm2lean.py` now reads COFF relocations (`IMAGE_REL_AMD64_REL32[_n]` against `.rdata`, tail calls by symbol).
With that, of the 14 modelled kernels of `lib/windows_amd64` only **x86_x1** translates.  The others stop at
importer guards that mirror limits of the x86 model:
* every vector kernel restores `xmm6`–`xmm15` with `vmovdqu xmm, [rsp+…]` **after `vzeroupper`** — the
  importer refuses any vector instruction after `vzeroupper` (`check_vzeroupper`);
* avx2_x8 / x9 / x10 probe their large frame with `or qword ptr [rsp-0x1000], 0` (stack guard page), an
  instruction form the model does not have.
So Windows needs, besides a `Win64` entry convention (`rcx`/`rdx`/`r8`, callee-saved `rsi`/`rdi`/`xmm6`–`15`) next
to `LibX86.Entry`: a 128-bit load after `vzeroupper` and the probe in the model (`Asm/X86.lean`, frozen: every
x86 proof imports it), or an extended instruction set with a lifting lemma, and then a proof of each frame.

## keccak320 kernel twins: what is in the way (probe, 2026-12-26)
`asm2lean.py` on the 26 `keccak320_<k>.o` of the Linux libraries: only the four scalar twins translate
(x86_x1 666 instructions, scalar_x1 2595, rv64_x1 5438, zbb_x1 3506).  The 22 vector twins use instruction
forms the models do not have, because a 80-byte node / 40-byte digest is not a multiple of the vector width:
* AVX2 (x2 … x10): an `xmm` memory operand form (`mem xmm5`: the fifth digest lane / tenth input lane);
* AVX-512: `vinserti32x4 …, xmmword ptr […], 1`;
* AArch64: `st1 {v.d}[1], [x]` (lane store) in the two-node kernels, `stur q, [x0, #40]` in the three-node ones;
* RVV: `vlsseg8e64.v` (strided segment load).
Each needs semantics in `Asm/X86.lean` / `Arm.lean` / `Riscv.lean`, a differential test, and the footprint /
alias / relocation lemmas of the model; and the library statement (`LibX86.Digest`, `Entry`, `Nodes.rho`) and the
generators are written for 64-byte nodes and 32-byte digests.

## Recommendation for a fully proved library
Windows, avx2_hybrid and the keccak320 twins all need instructions the frozen models lack.  Changing a model
file rebuilds every proof of that instruction set, so do it **once**: collect all additions (x86: `rdpid`,
`cpuid`, byte load/store, `or m64, imm` probe, 128-bit load after `vzeroupper`, the xmm memory forms,
`vinserti32x4`; AArch64: `st1` lane store, `stur q`; RISC-V: `vlsseg`), difftest them, parametrise node and
digest size in `Lib*`/`Nodes` and the generators, add the Win64 entry convention, then regenerate and rebuild
everything: 28 Linux programs × 2 hashes, 15 Windows programs × 2 hashes.  The first proofs took about 250 GB of
oleans and several hundred CPU-hours for 24 programs; this is roughly four times that, on a machine with the
disk for it (the library tables need all kernels of an instruction set present at once).

## Regeneration findings of the rebuild (2026-12-26/27, build VMs)
* avx512_x9 / avx512_x9d: today's `x86_all.py` gives a body plan with one extra cut (the scalar-node cut rule of
  `window()` was restricted to `avx2_*` in 507bc5d; the proved bodies were generated with the rule for every
  kernel).  `WINDOW_ALL=1` restores it; `PLAN_FILE=<json>` (+ `x86_mkplan.py`) reuses the cuts of a finished scan.
  With `WINDOW_ALL=1 … ONLY=B` all 22 + 22 dirs equal `results/gen_sha256.txt` and the plans equal the committed ones.
* x86_x1: the four recorded dir hashes are of `gen_plan_proof.py` at 970020d; today's generator only adds
  `import …X86Kernel`, `facts`, `facts_rdx` to the four `Seg.lean` and `aat_0` to `GenSX/Batch.lean` (slices and
  invariants byte-identical); the committed glue builds against them.
* avx2_x6: 12 dirs differ in the proof text of `seg_frame` only (`SEGFRAME_RW=0` reproduces the recorded hashes).
* Everything else (x86, AArch64, all 66 RISC-V dirs, all generated glue) regenerates byte-identically.
* Sizes: an avx2_x10 body or batch-exit slice needs ~20 GB and ~40 min; `Lib` of avx512_x9 ~42 GB, avx2_x6 ~29 GB.

## keccak320 assembly kernels: statement layer and the first proved twin (2026-12-27)
* Statement layer (new files, the keccak256 ones untouched): `Asm/K320/{Node,Library,LibX86,LibTable,LibArm,LibRv,
  Nodes,ArmEntry}.lean`, derived by `lean/mk_k320.py` from the keccak256 files with counted substitutions
  (80-byte nodes / 10 words, 40-byte digests / 5 words, `Spec.keccak320 80`, symbol prefix `keccaktree_keccak320_`).
* Tooling: `kttool` has a keccak320 mode per kernel (`k320 := true`: SHAKE padding, 10/5-word windows);
  `gen_plan_proof.py` `KT320=1` (node arithmetic, constant lanes 10..24 with 0x1f in lane 10); `find_plan.py` waits
  for five digest lanes on `k320_*` kernels.  Default (keccak256) generator output is byte-identical.
* Programs: the four scalar twins are imported from `lib/` (`Kernels/K320/{X86X1,ScalarX1,Rv64X1,ZbbX1}`, exact).
* **Proved: `keccaktree_keccak320_scalar_x1`, every count** (`Kernels/K320/ScalarX1/All.lean`, derived from the
  keccak256 proof by `lean/mk_k320_scalar_x1.py`; segments by `gen_segments_k320_scalar_x1.sh`): `scalar_x1_all`,
  `norm_thm`, `kernel`, `lib`; 613 bv_decide certificates, standard axioms only
  (`results/attestation/head/out_Head_k320_scalar_x1.txt`).  In place: not yet.
* Recipe for the other twins: same frame as the keccak256 kernel with shifted indices → regenerate the segments
  with `KT320=1` on the `k320_<k>` kttool entry, derive the glue by substitution, build.
