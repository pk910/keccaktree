# RISC-V model extension for the keccak320 twins (frozen 2026-12-27 13:03 UTC, VM2)

Frozen state: `vm/RV_MODEL_FROZEN` (sha256 of every changed file).  All diffs against the branch at d14067f:
`changes_to_existing_files.diff`; full files under `lean/`.

## What the four twins needed
`asm2lean.py riscv` on `lib/linux_riscv64/keccak320_{rv64_x1,zbb_x1,rvv,rvv_zvkb}.o`:
* rv64_x1, zbb_x1: translated before; no new form.
* rvv, rvv_zvkb: two new instruction forms, and one existing form used outside its old domain.  Nothing else
  was behind `vlsseg8e64.v`.

| form | assembly in the twins | Lean | semantics (one line) | tested |
|---|---|---|---|---|
| strided segment load | `vlsseg8e64.v v0,(a3),a6`, `vlsseg2e64.v v8,(a3),a6` | `.vlsseg d base nf x` | stride `x` must be a known constant, a multiple of 8, `< 2^63`; `sw = stride/8`; field `f < nf` of segment `l < vl` (register `d+f`, lane `l`) := word `sw·l + f` after the base; tail lanes stay.  RVV 1.0 §7.5, §7.8.2 | qemu, see below |
| strided segment store | `vssseg5e64.v v0,(a0),a6`, `… (sp),a6` | `.vssseg src base nf x` | as above, also `nf ≤ sw` (no overlapping segments: order unspecified, §7.8); word `sw·l + f` := register `src+f`, lane `l`; `vl = 0` stores nothing | qemu, see below |
| `vsetvli rd, rs1, e8, m<k>` with `avl > VLMAX` | `vsetvli a5,t3,e8,m8` in the input bounce copy (`80·vl` bytes, `VLMAX = VLEN` bytes) | `.vsetvlie8 d a lmul` (existing constructor, **semantics changed**) | `vl := min(avl, 8·vlmax·lmul)` bytes; before: the model failed when `avl > VLMAX` | qemu, see below |

### Two modelling decisions a reviewer should know
1. **The span.**  Both strided forms act on the contiguous span of `sw·(vl−1) + nf` words from the first to the
   last field.  The load reads the whole span with one `loadWords` and picks the field words; the store loads the
   span and stores it back with the field words replaced (`Riscv.strideWords`), so the words between segments are
   rewritten with their own values.  The final state is exactly the hardware's; what differs is only that the model
   also fails if the base is not word-aligned for `vl = 0` loads, and that the footprints (`Riscv.reads`,
   `Riscv.writes`) contain the gap words.  This is conservative (the model fails more often, never less) and it let
   every dependent proof reuse the `vlseg` / `vsseg` lemmas.  In the twins there is no gap on the store side
   (stride 40 = 5 words = `nf`); on the load side the gaps are words 8–9 of each node (`vlsseg8`) and the next
   node's words 0–7 (`vlsseg2`), all inside the batch's own nodes.
2. **The e8 `vsetvli` choice (controller review, 2026-12-27): no hardware assumption in the final statements.**
   RVV 1.0 §6.3 allows any `⌈avl/2⌉ ≤ vl ≤ VLMAX` for `VLMAX < avl < 2·VLMAX`, and the keccak320 RVV twins are in
   that window in the copy of a misaligned input (`80·vl` bytes at `e8, m8`, `VLMAX = 64·vlmax` bytes).
   * The frozen deterministic model `Riscv.exec` / `isa V` takes `vl = min(avl, VLMAX)` there, exactly as it does
     at the e64 `vsetvli` (it is the `min` instance, not the statement).  `Riscv.lean` was NOT changed again and
     the rebuild was not restarted.
   * **`Asm/RiscvChoiceB.lean` (new, additive; builds): `Riscv.isaChB V ch ch8`**, a second `Isa` over the same
     `Instr`:
     - `vsetvli … e64`: `vl = ch avl` (as `isaCh`), meant with `LegalVl V ch`;
     - `vsetvli … e8, m<k>`: `vl = ch8 k avl` bytes, meant with `LegalVl8 V ch8 := ∀ k, LegalVl (8·V·k) (ch8 k)`
       (the §6.3 window for `VLMAX = 8·V·k` bytes);
     - `vle8` / `vse8` for ANY byte count `vl`: `vl / 8` whole words as `Riscv.exec`, and for `r = vl % 8 ≠ 0`
       the low `r` bytes of one more word (`mergeLow`, `partWords`): a load keeps the other bytes of that
       register word (tail undisturbed — the same convention `setActive` has for lanes), a store keeps the other
       bytes of that memory word.  (`Riscv.exec` fails for `vl % 8 ≠ 0`.)
     - every other instruction: `execCh V ch` = `Riscv.exec V`.
     Proved there: `execChB_map`, `err_execChB` (it is an `Isa`), `execChB_not_e8` (= `isaCh` off the three e8
     instructions), `run_chB_no_e8`, `execChB_vle8_words` / `execChB_vse8_words` (= `Riscv.exec` when `vl` is
     whole words), `execChB_vsetvlie8_min`, `legal8_min`.
   * **Statement to prove for the misaligned keccak320 RVV twins:** over `isaChB V ch ch8` for every
     `ch`, `ch8` with `LegalVl V ch` and `LegalVl8 V ch8`.  Not yet proved; still needed in the core for it:
     the control-override / successor lemmas (`exec_ovr`, `exec_pc` analogues → `run_ovr_ann_chB`,
     `mkKernelRv…ChB`) and concrete byte-copy lemmas for a `vle8; vse8` pair of any byte count (the existing
     `copy8` is for whole words).  The existing keccak256 misaligned theorems (stated over `isa`) ask for at most
     `VLMAX` whole words at e8, where every legal `ch8` gives `avl`: they transfer to `isaChB` once those lemmas
     exist.
   * `isaChB` is not differentially tested for `vl % 8 ≠ 0` (qemu always grants `min`, a multiple of 8 here); the
     partial-word semantics is the byte-wise reading of §7.4 unit-stride loads/stores at `EEW = 8`.

## Trusted files changed
* `lean/Keccaktree/Asm/Riscv.lean`: constructors `vlsseg`, `vssseg`; their `exec` cases (comments cite §7.5,
  §7.8.2); `strideWords` + `strideWords_length`; `vsetvlie8` = `min`; header text.  No existing case touched
  otherwise.
* `lean/asm2lean.py` (class `Riscv`): translation of `vlsseg<nf>e64.v` / `vssseg<nf>e64.v` (unmasked only);
  `check_vtype` treats the two as e64 instructions; **three guard fixes found on the way** (output for the
  existing programs unchanged): a masked vector instruction (`v0.t`) is now rejected (before, the mask operand
  was silently dropped); `check_shift_counts` now treats `lbu` and `vsetvlie8` as writing their destination
  (before, a `li` constant was assumed to survive them; no kernel shifts by such a register).
* No `Entry` / `Digest` definition touched.

## Dependent core files (every `cases` on `Riscv.Instr`)
`RiscvHom` (`exec_map`: 2 new cases, `strideWords_map`; `err_exec` unchanged text), `RiscvReloc` (`decodes` += base
of both forms; `exec_reloc`; `strideWords_reloc`), `RiscvFoot` (`writes` of `vssseg` = the span; `exec_frame`),
`RiscvAlias` (`reads` of both = the span; `exec_local`), `RiscvAliasTrace` (`reads_ovr`, `writes_ovr`,
`cells_map`, `cells_reloc`), `RiscvEntryCtl` (`isVec` += both, they read `vl`; `exec_ovr`, `exec_pc`),
`RiscvSteps` (doc of `isVset` only), `Asm/Tools.lean` (`riscvStoreCells` of `vssseg`: the field cells),
`Kernels/RiscvAccSt` (`rvQuiet`), `Kernels/RiscvBytesV` (`exec_vsetvlie8_num` re-proved, same statement;
new `exec_vsetvlie8_min`).  `RiscvChoice.lean`, `RvVl.lean`, `LibRv.lean`: unchanged.
All for every `vlmax` (the semantics is parametric; the tests ran `vlmax` 2 / 4 / 8).
`analyze_paths.py` (untrusted): def/use of the two forms.

## Differential tests (qemu-riscv64 10.0.13, `-cpu rv64,v=true,vlen=<128|256|512>,zvkb=true,zbb=true`)
`difftest/rvgen.py`: the kernel-instruction set now includes the keccak320 objects (every distinct instruction of
all eight objects), a `stride` register role (multiples of 8, sometimes odd / negative values), and templates
34–39: `vlsseg` / `vssseg` with `nf` 2..8 and constant or random strides, with and without a `vsetvli` before;
e8 `vsetvli` at `VLMAX`, `VLMAX±1`, `2·VLMAX±1` and random `avl` up to `3·VLMAX`, alone and followed by a
`vle8`/`vse8` copy; the twins' input bounce sequence (the e8 copy loop, then `vlsseg8` + `vlsseg2`) and output
bounce sequence (`vssseg5`, e8 copy) for every node count.

| run | VLEN | states | agree | model err (not compared) | mismatching forms |
|---|---|---|---|---|---|
| seed 21 | 128 / 256 / 512 | 7800 each | 7679 / 7695 / 7686 | 121 / 105 / 114 | 0 / 0 / 0 |
| seed 22 | 128 / 256 / 512 | 7800 each | 7692 / 7716 / 7699 | 108 / 84 / 101 | 0 / 0 / 0 |

Of these, the forms containing `vlsseg`, `vssseg` or `vsetvlie8` (seed 21): 970 / 1030 / 960 states, of which
919 / 988 / 918 agree and 51 / 42 / 42 are model errors (strides the model refuses, misaligned bases).

**Negative control** (`vm/dt_mut.sh`): the same states against a model with three planted faults (load index
off by one, store drops the last field, e8 `vl` capped 8 too high) give 580 / 612 / 661 mismatching states in
24 / 27 / 32 forms — every one a form with `vlsseg`, `vssseg` or `vsetvlie8` — so the tests do see these
semantics.  The file was restored (same sha256) and the model output re-checked identical.
Logs: `difftest_logs/{dt1,dt2,dt1mut}/rv<VLEN>/report.txt`, `vm/dt1.log`, `vm/dt2.log`, `vm/dtmut.log`.

## Importer analyses on the twins
* `import_lib.py check`: the four keccak256 RISC-V programs are still `exact` (byte-identical output); the four
  twins are `exact` as `k320_rv64_x1`, `k320_zbb_x1`, `k320_rvv`, `k320_rvv_zvkb`
  (`Kernels/K320/{Rv64X1,ZbbX1,Rvv,RvvZvkb}/Program.lean`).
* `check_vtype` (no e64 instruction under an e8 setting, byte accesses only under one) passes on both RVV twins,
  including the copy loop whose head is reached under e64 (fall-through) and e8 (back edge).
* `check_shift_counts` passes (all vector shift counts are `li` constants < 64).
* Choice model: on aligned buffers the twins run one e64 `vsetvli` per batch and no e8 one, as the keccak256
  kernels, so `isaCh` covers them the same way.  On misaligned buffers see decision 2.
* Model-level execution (`Kernels/K320/<Ns>/Test.lean`, `#guard`): each twin against `Spec.keccak320 80` on test
  vectors, aligned and at byte offsets (1,0), (0,3), (5,7), … ; RVV at `vlmax` 2 / 4 / 8 with counts up to 17
  (several batches, the 8-node bounce cap, the two-pass e8 copy).  All pass without a model error
  (`vm/t320.log`).
