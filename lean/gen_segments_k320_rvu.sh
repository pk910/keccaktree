#!/bin/bash
# keccak320 twins of the 1-node RISC-V scalar kernels (Keccaktree/Kernels/K320/<Ns>): the segments of the
# all-count theorem for any buffer alignment.  As gen_segments_rvu.sh with the KT320 conventions of
# gen_segments_k320_scalar_x1.sh (kttool kernel k320_<k>, KT320=1: 10 input words, 5 digest words,
# NS=K320.<Ns>.<Gen>, PROG_NS=K320.<Ns>).  Step positions of the count-1 runs (position 0 = the entry `bnez`):
#   GenSE  [1, 18)        frame stores; a0/a1/a2 spilled (moves), control: sp only
#   GenSI  [23, 33)       aligned input: the 10 loads from the input node (t0 = the input pointer)
#   GenSJ  [506, 516)     misaligned input (run with the input at byte 1): the 10 loads from the bounce buffer
#                         (23 + 2 + 80*6 + 1 = 506)
#   GenSC  [33, core_end) the constant lanes and the 24 rounds, registers to registers (spills only);
#                         five digest lanes in a0..a4 at the end
#   GenSX  [sx_a, sx_b)   the restores
# The frame is 240 bytes (bounce buffer 80 bytes); the absolute stack words of the spills are those of the
# keccak256 kernels (count 131054, input pointer 131053, output pointer 131052, round spills 131055..131058).
# Usage: gen_segments_k320_rvu.sh <kernel> <Ns> <core_end> <sx_start> <sx_end>
#   rv64_x1 Rv64X1 5382 5397 5411;  zbb_x1 ZbbX1 3450 3465 3479
set -e
cd "$(dirname "$0")"
k=$1; ns=$2; CE=$3; SX_A=$4; SX_B=$5
K=k320_$k; D=Keccaktree/Kernels/K320/$ns
CNTV=2097155; INV=2097139; OUTV=2097123
mkdir -p plans
python3 find_plan.py $K 1 0 > plans/${K}_c1.json
K=$K CE=$CE SX_A=$SX_A SX_B=$SX_B python3 - <<'PY'
import json, os
k = os.environ['K']; ce, xa, xb = (int(os.environ[v]) for v in ('CE', 'SX_A', 'SX_B'))
p = json.load(open(f"plans/{k}_c1.json"))
cuts = [t for t in p["cuts"] if 33 < t + 1 < ce]
core = {"kernel": k, "count": 1, "lanes": 0, "entry": 33, "end": ce, "cuts": cuts,
        "rounds": [[0]] + [[min(i + 1, 24)] for i in range(len(cuts))] + [[24]]}
json.dump(core, open(f"plans/{k}_core.json", "w"))
for name, a, b, r in (("e", 1, 18, 0), ("in", 23, 33, 0), ("buf", 506, 516, 0), ("ex", xa, xb, 24)):
    json.dump({"kernel": k, "count": 1, "lanes": 0, "entry": a, "end": b, "cuts": [], "rounds": [[r], [r]]},
              open(f"plans/{k}_{name}.json", "w"))
PY
ctl0() { python3 -c "
import sys, ast
l = [l for l in open(sys.argv[1]).read().splitlines() if l.startswith('control words')][0]
print(','.join(str(x) for x in ast.literal_eval(l.split(':', 1)[1].strip())[0]))" "$1"; }
gen() { # name gendir end_ctl write_ok moves data inv0 invk mis
  [ -n "$ns" ] && [ -n "$2" ] && rm -rf "Keccaktree/Kernels/K320/$ns/$2"
  KT320=1 KT_MIS=$9 PLAN=plans/${K}_$1.json OUTDIR=$D/$2 GEN=$2 NS=K320.$ns.$2 PROG_NS=K320.$ns ISA=Riscv \
    ISA_EXPR="(Riscv.isa 2)" BATCH=1 SEG=1 END_CTL=$3 FORBID_CTL=266,267,268,$CNTV,$INV,$OUTV WRITE_OK="$4" \
    MOVES=$5 DATA=$6 INV0=$7 INVK=$8 python3 gen_plan_proof.py $K K320.$ns 1 0 > plans/gen_${K}_$1.log 2>&1
  echo "$2: $(grep 'control words' plans/gen_${K}_$1.log | cut -c1-160)"
}
gen core GenSC 258 "fun p => p.1 == 3 && decide (131055 ≤ p.2) && decide (p.2 ≤ 131058)" "" "" regs regs ""
C0=$(ctl0 plans/gen_${K}_core.log)
gen in GenSI "$C0" "fun _ => false" "" "" input regs ""
gen buf GenSJ "$C0" "fun _ => false" "" "" mem3 regs "1,0"
gen e GenSE 258 "fun p => p.1 == 3" "$CNTV:268,$INV:267,$OUTV:266" 0 input out ""
gen ex GenSX "" "fun _ => false" "" 0 input out ""
