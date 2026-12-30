#!/bin/bash
# keccak320 twin of scalar_x1 (Keccaktree/Kernels/K320/ScalarX1): the three segments of its all-count theorem.
# Same frame as scalar_x1 with shifted indices (the body loads 10 lanes and stores 5):
#   GenSE1  steps [0,6)        entry frame
#   GenSB   steps [7,2476)     loop body, one node; the count goes x2 -> [sp+112] -> x2
#   GenSX   steps [2478,2484)  epilogue
# cbz x2 at 6, subs x2 at 2476, b.ne at 2477, ret at 2484.  Usage: gen_segments_k320_scalar_x1.sh [build P]
set -e
cd "$(dirname "$0")"
mkdir -p plans
K=k320_scalar_x1; D=Keccaktree/Kernels/K320/ScalarX1
python3 find_plan.py $K 1 0 > plans/${K}_c1.json
python3 - <<'PY'
import json
K = "k320_scalar_x1"
p = json.load(open(f"plans/{K}_c1.json"))
cuts = [t for t in p["cuts"] if 7 < t + 1 < 2476]
body = {"kernel": K, "count": 1, "lanes": 0, "entry": 7, "end": 2476, "cuts": cuts,
        "rounds": [[0]] + [[min(i + 1, 24)] for i in range(len(cuts))] + [[24]]}
json.dump(body, open(f"plans/{K}_body.json", "w"))
for name, a, b, r in (("e1", 0, 6, 0), ("ex", 2478, 2484, 24)):
    json.dump({"kernel": K, "count": 1, "lanes": 0, "entry": a, "end": b, "cuts": [], "rounds": [[r], [r]]},
              open(f"plans/{K}_{name}.json", "w"))
PY
ctl0() { python3 -c "
import sys, ast
l = [l for l in open(sys.argv[1]).read().splitlines() if l.startswith('control words')][0]
print(','.join(str(x) for x in ast.literal_eval(l.split(':', 1)[1].strip())[0]))" "$1"; }
gen() { # name gendir end_ctl write_ok moves data loop
  rm -rf $D/$2
  KT320=1 PLAN=plans/${K}_$1.json OUTDIR=$D/$2 GEN=$2 NS=K320.ScalarX1.$2 PROG_NS=K320.ScalarX1 ISA=Arm BATCH=1 SEG=1 \
    END_CTL=$3 FORBID_CTL=258,2097411 WRITE_OK="$4" MOVES=$5 MOVE_CHAIN=1 FLAG_OBL=Arm.flagObl DATA=$6 LOOP=$7 \
    python3 gen_plan_proof.py $K K320.ScalarX1 1 0 > plans/gen_${K}_$1.log 2>&1
  echo "$2: $(grep 'control words' plans/gen_${K}_$1.log | cut -c1-160)"
}
gen body GenSB 287 "fun p => (p.1 == 3) || (p.1 == 2 && decide (0 ≤ p.2) && decide (p.2 < 5))" "258:258" "" 1
gen e1 GenSE1 "$(ctl0 plans/gen_${K}_body.log)" "fun p => p.1 == 3" "258:258" 0 ""
gen ex GenSX "" "fun _ => false" "" 0 ""
if [ "$1" = build ]; then
  P=${2:-4}
  for g in GenSE1 GenSX GenSB; do
    ./build_plan.sh K320.ScalarX1 $g "$(ls $D/$g/Slice*.lean | wc -l)" "$P"
    lake build Keccaktree.Kernels.K320.ScalarX1.$g.Seg 2>&1 | grep -E "error|Built Keccaktree.Kernels.K320.ScalarX1.$g.Seg"
  done
fi
