#!/bin/bash
# Generate (and optionally build) the four segments of x86_x1's all-count theorem
# (Keccaktree/Kernels/Win/K320/X86X1/All.lean; keccak320 twin, derived by hand from gen_segments_win_x86_x1.sh with the
# indices of gen_segments_k320_x86_x1.sh (body [15,4338), epilogue [4340,4349), 5 digest lanes): the Win64 driver with the keccak320 indices):
#   GenSE1  steps [0,9)      entry: pushes, frame          (keeps r8)   [Win64: rsi, rdi pushed too]
#   GenSE3  steps [11,15)    spills of rcx/rdx/r8, r15     (r8 -> count word [rsp+424])
#   GenSB   steps [15,4338)  loop body, one node, end cut = start cut (LOOP=1)
#   GenSX   steps [4340,4349) epilogue (add rsp, pops)
# The count-dependent instructions (test/je at 9/10, dec/jne at 658/659, ret at 669) are the
# concrete lemmas of Asm/X86Steps.lean.  Usage: gen_segments_win_k320_x86_x1.sh [build P]
set -e
cd "$(dirname "$0")"
mkdir -p plans
python3 find_plan.py win_k320_x86_x1 1 0 > plans/win_k320_x86_x1_c1.json
python3 - <<'PY'
import json
p = json.load(open("plans/win_k320_x86_x1_c1.json"))
cuts = [t for t in p["cuts"] if 15 < t + 1 < 4338]
body = {"kernel": "win_k320_x86_x1", "count": 1, "lanes": 0, "entry": 15, "end": 4338, "cuts": cuts,
        "rounds": [[0]] + [[min(i + 1, 24)] for i in range(len(cuts))] + [[24]]}
json.dump(body, open("plans/win_k320_x86_x1_body.json", "w"))
for name, a, b, r in (("e1", 0, 9, 0), ("e3", 11, 15, 0), ("ex", 4340, 4349, 24)):
    json.dump({"kernel": "win_k320_x86_x1", "count": 1, "lanes": 0, "entry": a, "end": b, "cuts": [], "rounds": [[r], [r]]},
              open(f"plans/win_k320_x86_x1_{name}.json", "w"))
PY
ctl0() { python3 -c "
import sys, ast
l = [l for l in open(sys.argv[1]).read().splitlines() if l.startswith('control words')][0]
print(','.join(str(x) for x in ast.literal_eval(l.split(':', 1)[1].strip())[0]))" "$1"; }
gen() { # name gendir end_ctl write_ok moves data loop
  rm -rf Keccaktree/Kernels/Win/K320/X86X1/$2
  KTWIN=1 KT320=1 PLAN=plans/win_k320_x86_x1_$1.json OUTDIR=Keccaktree/Kernels/Win/K320/X86X1/$2 GEN=$2 NS=Win.K320.X86X1.$2 PROG_NS=Win.K320.X86X1 ISA=X86 BATCH=1 SEG=1 \
    END_CTL=$3 FORBID_CTL=264,2097283 WRITE_OK="$4" MOVES=$5 DATA=$6 LOOP=$7 \
    python3 gen_plan_proof.py win_k320_x86_x1 Win.K320.X86X1 1 0 > plans/gen_win_k320_x86_x1_$1.log 2>&1
  echo "$2: $(grep 'control words' plans/gen_win_k320_x86_x1_$1.log | cut -c1-120)"
}
gen body GenSB 260 "fun p => (p.1 == 3 && p.2 != 131062) || (p.1 == 2 && decide (0 ≤ p.2) && decide (p.2 < 5))" "" "" 1
gen e3 GenSE3 "$(ctl0 plans/gen_win_k320_x86_x1_body.log)" "fun p => p.1 == 3" "2097283:264" 0 ""
gen e1 GenSE1 "$(ctl0 plans/gen_win_k320_x86_x1_e3.log)" "fun p => p.1 == 3 && p.2 != 131062" "264:264" 0 ""
gen ex GenSX "" "fun _ => false" "" 0 ""
if [ "$1" = build ]; then
  P=${2:-4}
  for g in GenSE1 GenSE3 GenSX GenSB; do
    ./build_plan.sh Win.K320.X86X1 $g "$(ls Keccaktree/Kernels/Win/K320/X86X1/$g/Slice*.lean | wc -l)" "$P"
    lake build Keccaktree.Kernels.Win.K320.X86X1.$g.Seg 2>&1 | grep -E "error|Built Keccaktree.Kernels.Win.K320.X86X1.$g.Seg"
  done
  lake build Keccaktree.Kernels.Win.K320.X86X1.All
fi
