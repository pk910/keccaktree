# x86 model extension (frozen 2026-12-27 13:19 UTC, VM3 `/root/kt2/lean`)

Sha256 of every changed core file: `X86_MODEL_FROZEN` (same directory). Base: branch
`lean-verification-head` d14067f. Sources: `lean/` in this directory (repo-relative paths).

## What translates now
`asm2lean.py x86` translates all 60 kernel objects: 15 + 15 of `lib/linux_amd64` (keccak256, keccak320),
15 + 15 of `lib/windows_amd64`. The 14 committed Linux keccak256 `Program.lean` are byte-identical
(`import_lib.py check`: exact; `avx2_hybrid` has no committed program yet). No existing program changed.

## New instruction forms (15 constructors, appended after `nop`; old constructor numbering unchanged)

| constructor | assembly form | semantics (one line) | used by | tested |
|---|---|---|---|---|
| `ormi m imm` | `or qword ptr [m], imm8` | word := word OR sign-extended imm; flags not modelled (translator: no flag reader may follow) | Win64 stack probe of avx2_x8/x9/x10 (256 + 320) | native: 102 states, 99 agree, 3 model-err, 0 mismatch |
| `rdpid d` | `rdpid r64` | d := low 32 bits of oracle word `4·pc`, zero-extended; no flags | avx2_hybrid | native (CPU has RDPID): 136 / 136 agree (oracle := hardware result with random upper bits) |
| `cpuid` | `cpuid` | rax, rbx, rcx, rdx := low 32 bits of oracle words `4·pc + 0..3`; no flags; any leaf | avx2_hybrid | native: 126 / 126 agree (same method) |
| `movzxb d s` | `movzx r32, r8` (low-byte registers only) | d := s AND 0xff | avx2_hybrid | native: 126 / 126 |
| `mov32 d s` | `mov r32, r32` | d := s AND 0xffffffff | avx2_hybrid | native: 134 / 134 |
| `shr32 d imm` | `shr r32, imm` (0 < imm < 32) | d := (d AND 0xffffffff) >> (imm mod 32); flags not modelled | avx2_hybrid | native: 128 / 128 |
| `inc32 d` | `inc r32` | d := (d + 1) AND 0xffffffff; flags not modelled | avx2_hybrid | native: 132 / 132 |
| `setcc c d` | `setcc r8` (low-byte registers) | byte 0 of d := 1 if c else 0; bits 8..63 unchanged; no flags | avx2_hybrid | native, after every modelled flag setter: 316 states, 273 agree, 41 model-err, 2 mismatch (both in the setter: `cmp`/`sub` on a non-number, domain M7/M12 of notes/diff.md) |
| `leaw d off` | `lea r64, [rip + .bss + off]` | d := pointer ⟨rData = region 5, off⟩ | avx2_hybrid (`.Lcore`) | native: 122 / 122 |
| `loadb d base idx` | `movzx r32, byte ptr [base + idx*1]` | d := byte at pointer(base) + number(idx) (fails unless base decodes and idx is a number) | avx2_hybrid | native: 102 / 102 (regions 1, 2, 3, 5) |
| `storeb base idx s` | `mov byte ptr [base + idx*1], r8` | that byte := s AND 0xff (a load and a store of its word; fails on the constants) | avx2_hybrid | native: 132 / 132 |
| `vextr128 lanes d a imm` | `vextracti128 xmm, ymm, imm`; `vextracti32x4 xmm, ymm/zmm, imm` | d := 128-bit lane `imm mod (lanes/2)` of a; rest of d zeroed | keccak320 twins | native (VEX): 140 / 140; SDE `-spr` (EVEX): 154 / 154 |
| `vextracti64x4 m a imm` | `vextracti64x4 ymmword ptr [m], zmm, imm` | store lanes `4·(imm mod 2) ..+3` of a | keccak320 AVX-512 twins | SDE: 146 states, 139 agree, 7 model-err (misaligned address), 0 mismatch |
| `vinserti32x4 d a b imm` | `vinserti32x4 zmm, zmm, xmm/m128, imm` | d := a with 128-bit lane `imm mod 4` replaced by b | keccak320 AVX-512 twins | SDE: 204 states, 198 agree, 6 model-err, 0 mismatch |
| `vstoreh m s` | `vmovhpd qword ptr [m], xmm`; `vpextrq qword ptr [m], xmm, 1` | store lane 1 of s | keccak320 twins | native: 218 states, 213 agree, 5 model-err; SDE: 24 states, 22 agree, 2 model-err; 0 mismatch |

Forms translated to **existing** constructors (no semantics change):
* `vmovq xmm, m64` → `.vmov 1 d (.mem m) none` (one lane loaded, the rest zeroed); `vmovq m64, xmm` and
  `vpextrq m64, xmm, 0` → `.vstore 1 m s`; tested as kernel instructions (in the `vmov`/`vstore` rows of the reports).
* `vinserti32x4 ymm, ymm, xmm/m128, imm` → `.vinserti128` (the 256-bit EVEX form; SDE: 92 states, 0 mismatch).
* `mov r32, imm ≥ 0`, `xor r32, r32`, `cmp r32, imm`, `cmp r32, r32` (new: both upper halves must be known zero,
  `check_r32`) → the 64-bit constructors, as before.

"model-err" = the model refuses the state (misaligned address, non-number where a number is needed); nothing is
claimed there, and the kernel theorems prove no failure.

## Oracle (nondeterministic results)
`rdpid` / `cpuid` read `State.oracle q = mem rRodata q`: the memory function at the constants' region, which no
load reads (loads there read the `rodata` image) and no store writes (stores there fail). `Entry` leaves memory
outside the input arbitrary, so every theorem holds for every result. The cell is indexed by the instruction index;
the translator (`check_oracle`) rejects a program in which such an instruction lies on a control-flow cycle, so each
execution in a call reads its own cell. No field was added to `State` (it is shared with AArch64 and RISC-V).

## Writable data
New region `rData = 5` (`.bss` of the object). `Reloc.ok` gained the conjunct `δ rData = 0` (relocations move the
input and output regions only; needed for `leaw` to commute with relocation). This is a proof-infrastructure
definition shared with the AArch64 / RISC-V developments: their `rho_ok` in `Asm/Nodes.lean`, `Asm/K320/Nodes.lean`
were adapted (one `rfl` each) and the whole Asm core of all three instruction sets builds.

## `vzeroupper` (guard made precise, semantics unchanged)
The model's `vzeroupper` still keeps the upper lanes. `check_vzeroupper` is now a forward analysis of the set of
registers whose model value may differ from the CPU's (0–15 after `vzeroupper`): allowed are reads of their low two
lanes (`vmov`/`vstore` with ≤ 2 lanes, `vstoreh`) and an unmasked `vmov` into such a register, which ends the
difference (the model writes every lane, loaded lanes and zeros above, as a VEX/EVEX load does). Anything else
vector, and a `call`, is rejected; `vzeroupper` inside a called routine is rejected. Tested: `vzeroupper` alone
128 / 128 and `vzeroupper; vmovdqu/vmovdqa xmm, [m]` / `vzeroupper; vmovdqu [m], xmm` 254 states, 249 agree,
5 model-err, 0 mismatch (comparison: reloaded registers on all lanes, the others on lanes 0–1 with the hardware's
upper lanes checked to be zero). This is what lets the Win64 epilogues (`vzeroupper`, then `vmovdqu xmm6–15,
[rsp+…]`) translate.

## Dependent core files (cases for every new constructor)
`Hom.lean` (`exec_map`, `err_exec`), `Footprint.lean` (`writes`, `exec_frame`), `Reloc.lean` (`exec_reloc`,
`decodes` in X86.lean), `AliasBase.lean` (`reads`), `Alias.lean` (`exec_local`), `AliasTrace.lean` (`fpMems`,
`fpRegs`, `decOk_of_exec`, `cells_map`, `cells_reloc`), `EntryCtl.lean` (`ctlOk`: `setcc` reads the flags;
`exec_ovr`), `X86Ann.lean` (`exec_pcX`, `exec_depthX`), `Rodata.lean` (`noReadW`), `Iter.lean`, `Nodes.lean`,
`K320/Nodes.lean`, `X86Kernel.lean` (`Reloc.ok` shape), `Tools.lean` (kttool store cells), `Tools/Diff.lean`
(region 5). `Machine.lean`, `Exec.lean`, `Library.lean`, `LibX86.lean` are unchanged.

## Differential test (lean/difftest, run on VM3: AMD EPYC, AVX2 + RDPID, no AVX-512)
`run_x86.sh /root/diff/x5 15 4 60`: every distinct non-control instruction of the 60 objects (ELF and COFF; 4 states
each) + 60 instances per template form.
* VEX / scalar / control, native: 22980 states, 22109 agree, 778 model-err, 81 aligned-move faults, 12 mismatches in
  8 forms, all in previously documented domain classes of notes/diff.md and none in a new form: `add [m], imm` on a
  pointer word (M12, 4), `cmp r, [m]` with a pointer word in memory (M13, 2), `cmp`/`sub` on a non-number followed
  by a flag reader (M7/M12, 6).
* EVEX, Intel SDE 9.58 `-spr` (the CPU has no AVX-512): 12624 states, 12588 agree, 36 model-err, 0 mismatch.
* Translator guards (`translator_guards.sh`, x86 part): 34 cases, all as expected (the AArch64 / RISC-V cases need
  cross toolchains that are not on this VM).
Logs: `difftest_logs/`.

## Untested forms
None of the new forms is untested. Not exercised: `rdpid`/`cpuid` results other than this CPU's (the model claims
nothing about the value), and `rdpid`/`cpuid` in multi-instruction snippets (the oracle injection covers
single-instruction snippets).

## Trusted-file changes
* `Asm/X86.lean`: the 15 constructors, `rData`, `lo32`, `State.oracle`, `byteWord`, `byteShift`, `withByteAddr`,
  15 `exec` cases, `decodes` cases, header comment. No existing case changed.
* `asm2lean.py`: the new forms, `.bss` relocations (`bss_target`), `byteop`, `gpr8`/`gpr64`, `check_vzeroupper`
  (precise), `check_oracle` (new), `check_flags` (`setcc` is a flag reader; `ormi`/`shr32`/`inc32` unmodelled flag
  writers), `check_r32` (the faithful 32-bit forms; `cmp r32, r32`; `rdpid`/`cpuid` clear upper halves).
* Not yet changed (step 3): `Lib*`, `Dispatch.lean`, entry definitions.
