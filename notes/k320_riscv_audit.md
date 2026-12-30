# Audit of the keccak320 RISC-V statement definitions (2026-12-27, VM2 successor agent)

Method.  (1) Scalar files: `mk_k320_rv.py` (counted substitutions) was re-run from the CURRENT keccak256
sources of the checkout (f22c86a, incl. the rho_ok fix) into a scratch dir; every output is byte-identical
to the file on the VM (and in final/lean/).  (2) Every definition that occurs in a final theorem's type was
diffed against its keccak256 source line by line.  (3) The resolved names in the final statements are
printed with `set_option pp.fullNames true` + `#check` in the Head files (axioms/ outputs).

Stubs deleted first (VM and final/): K320/{Rv64X1,ZbbX1}/{GenSCStub,AllT,AllUT,InPlaceAllT}.lean,
K320/RvLibUT.lean, their oleans, and the stub generators vm/k320s_stub{,2}.py (moved to vm/attic on the VM,
deleted here).  `grep -rlE '^\s*axiom|GenSCStub|AllUT|AllT|InPlaceAllT|RvLibUT' Keccaktree vm` on the VM: only a
comment line in Asm/Loop.lean ("axiom-free").

| definition | file | keccak256 source | differences | verdict |
|---|---|---|---|---|
| `rho m` (80 in / 40 out bytes) | K320/RiscvCommon | Kernels/RiscvCommon `rho` | 64→80, 32→40 only | PASS (regenerated identical) |
| `nodeWordsB input m n w` | K320/RiscvBytes | Kernels/RiscvBytes | `64 * n` → `80 * n` | PASS |
| `DigestB mi mo input S n` | K320/RiscvBytes | Kernels/RiscvBytes | `j < 32`→`j < 40`, `32 * n`→`40 * n`, `Spec.keccak256 64`→`Spec.keccak320 80` | PASS |
| `EntryRU mi mo off count input S` | K320/LibRvU | Kernels/LibRvU | a1 `mi + 80·off`, a0 `mo + 40·off`; other fields identical | PASS |
| `EntryRvU` | K320/LibRvU | Kernels/LibRvU | bound `80 * (off + count) ≤ 2^54` | PASS |
| `NormThmRvU`, `NormThmRvUCh` | K320/LibRvU | Kernels/LibRvU | bound 80, `K320.Library.Outcome` | PASS |
| `mkKernelRvU`, `mkKernelRvUCh` | K320/LibRvU | Kernels/LibRvU | `K320.Library.KernelThm` (a construction, its type is checked) | PASS |
| `NormThmRvCh`, `mkKernelRvCh`, `lib_rv_ch` | K320/RvvBase | Asm/RiscvChoice (LibRv part) | bound 80, `K320.Library.*`, opens `K320.LibX86/LibTable` (EntryR/EntryRv/Digest are the K320 ones) | PASS; duplicate of the generated Asm/K320/RiscvChoice.lean (same text up to names) |
| `Entry off count input S` (RVV, aligned) | K320/RvvCommon | Kernels/RvvCommon `Entry` | a1 `80 * off`, a0 `40 * off`; other fields identical | PASS |
| `NormThmRvUChB V mi mo ch ch8 …` | K320/RvvCommonUB | K320/LibRvU `NormThmRvUCh` | `Riscv.isaCh V ch` → `Riscv.isaChB V ch ch8`; nothing else | PASS (new: no keccak256 analogue over isaChB) |
| `mkKernelRvUChB` | K320/RvvCommonUB | K320/LibRvU `mkKernelRvUCh` | isaChB, `run_ovr_ann_chB` | PASS |
| `RV`, `RVc` abbrevs | K320/<Ns>/All, AllB | Kernels/<Ns>/All | `Riscv.isa V`, `Riscv.isaCh V ch`, AllB: `Riscv.isaChB V ch ch8` | PASS |
| `RvVlV.rvv`, `rvv_zvkb` (vl annotation) | K320/RvVlV | Kernels/RvVl | instruction indices of the twins; correctness is a proved obligation (`*_ok`), not trusted | PASS (not a statement) |
| `RvVlScalar.*` | K320/RvVlScalar | Kernels/RvVl | as above | PASS (not a statement) |
| statement layer `K320.LibX86.Digest`, `K320.LibTable.EntryR/EntryRv`, `K320.Library.*`, `K320.Nodes.rho` | Asm/K320 (committed, mk_k320.py) | Asm/* | reviewed before (committed) | not re-audited |

Notes.
* `Asm/K320/LibAliasGen.lean` was also written by `mk_k320_rv.py` on the VM; it differed from the committed one
  (written by `mk_k320_inplace.py`) only in two comment lines.  The committed file was restored on the VM and
  `mk_k320_rv.py` no longer writes it (final/lean/mk_k320_rv.py).
* Proof-internal definitions (`Mid`, `H3`, `T2`, `MProgB`, `bufOutB`, `MBodyB`, `MidB`, `bStepsB`, `MFrameB`,
  `stepsB`, `CopiedB`, `np8`, `CopyProg`, `SPw`, `BUFw`, `nb`, `stepsUB`) do not occur in the final statements'
  hypotheses or conclusions except as step counts (`steps`), which are existential content of the theorem.
* `AllB.all_chB` does not assume `LegalVl8` for `ch8` (the aligned path executes no e8 instruction): stronger, fine.
* No definition failed; nothing was regenerated.
