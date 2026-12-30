#!/bin/bash
# keccak320 twin of x86_x1 (Keccaktree/Kernels/K320/X86X1): the four segments of its all-count theorem.
# Same frame as x86_x1 (gen_segments_x86_x1.sh) with shifted indices (the body loads 10 lanes and stores 5):
#   GenSE1  steps [0,7)        entry: pushes, frame          (keeps rdx)
#   GenSE3  steps [9,13)       spills of rdi/rsi/rdx, r15    (rdx -> count word [rsp+424])
#   GenSB   steps [13,4336)    loop body, one node, end cut = start cut (LOOP=1)
#   GenSX   steps [4338,4345)  epilogue (add rsp, pops)
# test/je at instructions 7/8, dec/jne at 656/657 (steps 4336/4337), ret at 665 (step 4345).
# Usage: gen_segments_k320_x86_x1.sh [build P]
set -e
cd "$(dirname "$0")"
mkdir -p plans
K=k320_x86_x1; D=Keccaktree/Kernels/K320/X86X1
python3 find_plan.py $K 1 0 > plans/${K}_c1.json
python3 - <<'PY'
import json
K = "k320_x86_x1"
p = json.load(open(f"plans/{K}_c1.json"))
assert p["end"] == 4346, p["end"]
cuts = [t for t in p["cuts"] if 13 < t + 1 < 4336]
body = {"kernel": K, "count": 1, "lanes": 0, "entry": 13, "end": 4336, "cuts": cuts,
        "rounds": [[0]] + [[min(i + 1, 24)] for i in range(len(cuts))] + [[24]]}
json.dump(body, open(f"plans/{K}_body.json", "w"))
for name, a, b, r in (("e1", 0, 7, 0), ("e3", 9, 13, 0), ("ex", 4338, 4345, 24)):
    json.dump({"kernel": K, "count": 1, "lanes": 0, "entry": a, "end": b, "cuts": [], "rounds": [[r], [r]]},
              open(f"plans/{K}_{name}.json", "w"))
PY
ctl0() { python3 -c "
import sys, ast
l = [l for l in open(sys.argv[1]).read().splitlines() if l.startswith('control words')][0]
print(','.join(str(x) for x in ast.literal_eval(l.split(':', 1)[1].strip())[0]))" "$1"; }
gen() { # name gendir end_ctl write_ok moves data loop
  rm -rf $D/$2
  KT320=1 PLAN=plans/${K}_$1.json OUTDIR=$D/$2 GEN=$2 NS=K320.X86X1.$2 PROG_NS=K320.X86X1 ISA=X86 BATCH=1 SEG=1 \
    END_CTL=$3 FORBID_CTL=258,2097315 WRITE_OK="$4" MOVES=$5 DATA=$6 LOOP=$7 \
    python3 gen_plan_proof.py $K K320.X86X1 1 0 > plans/gen_${K}_$1.log 2>&1
  echo "$2: $(grep 'control words' plans/gen_${K}_$1.log | cut -c1-120)"
}
gen body GenSB 260 "fun p => (p.1 == 3 && p.2 != 131064) || (p.1 == 2 && decide (0 ≤ p.2) && decide (p.2 < 5))" "" "" 1
gen e3 GenSE3 "$(ctl0 plans/gen_${K}_body.log)" "fun p => p.1 == 3" "2097315:258" 0 ""
gen e1 GenSE1 "$(ctl0 plans/gen_${K}_e3.log)" "fun p => p.1 == 3 && p.2 != 131064" "258:258" 0 ""
gen ex GenSX "" "fun _ => false" "" 0 ""
