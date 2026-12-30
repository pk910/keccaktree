# AArch64 model extension (frozen 2026-12-27 12:58 UTC, VM1)

Base: branch lean-verification-head d14067f.  sha256 of the frozen files: `ARM_MODEL_FROZEN` (copy of
/root/kt/lean/vm/ARM_MODEL_FROZEN).

## Trusted files changed
* `lean/Keccaktree/Asm/Arm.lean`: one new register operand, `LReg.dh n` = the 64-bit element 1 (bits 64..127)
  of vector register `n`; `regWords` (`[lane s n 1]`), `regSize` (8), `loadReg` (lane 1 := the word, lane 0 kept).
  No `Instr` constructor was added, `exec` is textually unchanged.  Comments cite the Arm ARM (DDI 0487)
  chapters C6.2 / C7.2 by instruction title (ST1 / LD1 (single structure), LDUR / STUR).
* `lean/asm2lean.py` (class `Arm.translate`), new forms:
  | assembly form | Lean | semantics (one line) | tested |
  |---|---|---|---|
  | `st1 {v<n>.d}[1], [<base>]` | `.str (.dh n) base (0)` | Mem[X[base], 8] := element 1 of V[n] | qemu difftest: 16 kernel states + 402 template states, 0 mismatches |
  | `ld1 {v<n>.d}[1], [<base>]` | `.ldr (.dh n) base (0)` | element 1 of V[n] := Mem[X[base], 8], element 0 kept | 386 template states, 0 mismatches (not used by any kernel) |
  | `stur <q|d|x><n>, [<base>, #off]` | `.str (.q|.d|.x n) base (off)` | as `str` at X[base] + off (unscaled signed 9-bit offset, no write-back) | 16 kernel states + 366 template states, 0 mismatches |
  | `ldur <q|d|x><n>, [<base>, #off]` | `.ldr (.q|.d|.x n) base (off)` | as `ldr` at X[base] + off | 336 template states (q, x), 0 mismatches (not used by any kernel; `ldur d` has the `ldr d` imprecision M2 and is caught by `check_dload` like `ldr d`) |
  Everything else of these mnemonics (element 0, other element sizes, multi-register `st1`/`ld1`, post-index,
  write-back, `w` registers) is rejected (`ValueError`).
  `check_dload` is unchanged and stays sound: after a `d` load, `.str (.dh ..)`, `.ldr (.dh ..)` and any `stur q/d`
  are not in its whitelist, so they raise.
* `lean/import_lib.py`: the seven vector AArch64 twins added to the controller's `k320_` list (same naming).

## Untrusted core files changed (proof cases for `dh`)
* `Asm/ArmHom.lean` (`loadReg_map`), `Asm/ArmReloc.lean` (`loadReg_reloc`): one case each.
* Unchanged and still building: `ArmFootprint`, `ArmAlias`, `ArmAliasTrace`, `ArmFlags`, `ArmSteps`, `ArmEntry`,
  `ArmEntryCtl`, `LibArm`, `Tools.lean` (`armStoreCells` uses `regSize`: a `dh` store is one cell).  Their
  `cases r <;> rfl` proofs cover the new operand; the footprint (`writes`/`reads`), relocation (`decodes`),
  alias and flag lemmas are stated for `.str`/`.ldr` with any `LReg`.
* Not updated: `analyze_paths.py` (audit tool, regex `(.x|.q|.d N)`; not part of any proof pipeline).

## Why an operand and not an instruction
`st1 {v.d}[1], [x]` is a one-word store like `str d`; as an `LReg` it reuses the `.str` cases of every core
file and of the generators (which never look at the operand kind).  The model gains two operand uses with no
machine instruction (`ldp`/`stp` with a `dh` operand, `ldrlit` of `dh`); the translator never emits them.

## Programs
`python3 import_lib.py check`: 37 exact (the 26 keccak256 programs byte-identical, + x86_x1/rv64_x1/zbb_x1 twins,
+ all 8 AArch64 twins `Kernels/K320/<Ns>/Program.lean`).  No further unmodelled form appeared behind `st1`/`stur`.
`check-darwin` (llvm-objdump 19): all 16 AArch64 objects (8 + 8 twins) have the same words and relocation
targets in lib/darwin_arm64 and lib/linux_arm64.

## Differential test (qemu-aarch64 -cpu max, lean/difftest, objects from lib/linux_arm64 incl. the twins)
| run | states | agree | model err (not compared) | mismatch | mismatching forms |
|---|---|---|---|---|---|
| seed 15, 4 states/kernel instr, 60/template | 38796 | 38574 | 100 | 122 | `ldr d` / `ldp d` only (M2, guarded) |
| seed 16, 2, 60 | 21438 | 21248 | 85 | 105 | same |
| seed 17, 2, 60 | 21438 | 21259 | 92 | 87 | same |
`armgen.py`: templates 30-33 (st1, ld1, stur, ldur), `bti` skipped in the kernel instruction list (the landing
pad is dropped by the translator); `run_arm.sh`: also disassembles the keccak320 objects.  Logs: difftest_logs/.
