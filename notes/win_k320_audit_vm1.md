# Windows keccak320 statement layer as used on VM1 (2026-12-29)

The layer is VM3's (mk_win_k320.py); VM1 did not write or edit it. sha256 of the seven Asm/K320/*Win*.lean files on
VM1 is the same as in lean/.work/x86_vm3/lean. Full diffs: gen_patches/k320_linux_vs_win_statement.diff.

## Asm/K320/LibWin64.lean vs Asm/K320/LibX86.lean (Linux keccak320)
| definition | difference |
|---|---|
| `Entry` (structure) | `rdx : getGD 2 = count` -> `r8 : getGD 8 = count`; `rsi : getGD 6 = ⟨rInput, 80*off⟩` -> `rdx : getGD 2 = ⟨rInput, 80*off⟩`; `rdi : getGD 7 = ⟨rOutput, 40*off⟩` -> `rcx : getGD 1 = ⟨rOutput, 40*off⟩`. `ctrl`, `ok`, `rsp`, `inp` and the sizes 80 / 40 are unchanged. These are the Win64 argument registers. |
| `EntryX86` -> `EntryWin` | renamed only, body text the same (bound `80 * (off + count) ≤ 2^54` unchanged) |
| `Digest` | no difference |
| `NormThm`, `mkKernel`, `ovr` lemma | `EntryX86` -> `EntryWin` only |
| namespace, doc strings | `K320.LibX86` -> `K320.LibWin64`; "x86" -> "Win64" in the docs |

## Asm/K320/LibAliasWin.lean (namespace K320.LibAliasW) vs Asm/K320/LibAlias.lean
| definition | difference |
|---|---|
| `EntryAlX86` -> `EntryAlWin` | renamed only, body text the same (over `K320.LibWin64.Entry`, opened) |
| `OutcomeAl`, `inplace_lift`, `kernelAl`-maker, `lib_inplace_x86` -> `lib_inplace_win` | `EntryX86`/`EntryAlX86` -> `EntryWin`/`EntryAlWin`; proof terms use `hE.r8 / hE.rdx / hE.rcx` |
| `done_eq_of_rdi` -> `done_eq_of_rcx` | the output register `getGD 7` -> `getGD 1` (lemma, not a statement) |

The remaining files K320/{X86KernelWin, X86AnnWin, X86AliasIsaWin, X86AnnAlWin, X86AccFrWin} hold only proof
infrastructure. The kernel checks every theorem against the types above.

`#check` of the first proved kernel (axioms/out_wk320_avx2_x2.txt):
`Win.K320.Avx2X2.Lib.kernel : K320.Library.KernelThm X86.isa K320.LibWin64.EntryWin K320.LibWin64.Digest`,
`Win.K320.Avx2X2.InPlaceAll.kernelAl : K320.Library.KernelThm X86.isaAl K320.LibAliasW.EntryAlWin K320.LibWin64.Digest`.
No finding.
