#!/bin/bash
# keccak320 twins of the RVV kernels (Keccaktree/Kernels/K320/{Rvv,RvvZvkb}): the body variants of the
# all-count theorem (Keccaktree/Kernels/K320/<Ns>/All.lean).  GenB<w> = the batch body with vl = w
# (w = 1..VLMAX), from the aligned count-w run, positions [9, SUB): instruction 13 `li a6, 80` (the stride
# of the two strided segment loads, so a constant of the segment), `mv a3, a1`, `beqz a7`, the loads, the
# rounds, `vssseg5e64`, the pointer advances (80·vl, 40·vl) .. the `sub a2, a2, t0`.  The frame (entry
# test, sp, t5 = 1<<63, a7 = (a0|a1)&7), the head (mv, beqz a7, vsetvli) and the back edge (sub, bnez a2)
# are concrete steps of All.lean (K320/RvvCommon.lean).
# Usage: gen_segments_k320_rvv.sh <kernel> <Ns> <ProgNs> <VLMAX> <sub_pos> [w ...]   (default: all w)
#   kernel = k320_rvv_v2 ... (kttool entry), Ns = RvvV2 ... (under Kernels/K320), ProgNs = Rvv | RvvZvkb,
#   sub_pos = position of `sub a2, a2, t0` in the aligned run (5787 rvv, 3179 rvv_zvkb; the same for every w).
set -e
cd "$(dirname "$0")"
k=$1; ns=$2; pns=$3; V=$4; SUBP=$5; shift 5
WS=${*:-$(seq 1 $V)}
case "$ns" in RvvV2|RvvV4|RvvV8|RvvZvkbV2|RvvZvkbV4|RvvZvkbV8) ;; *) echo "bad Ns $ns"; exit 1;; esac
mkdir -p plans
for w in $WS; do
  case "$w" in 1|2|3|4|5|6|7|8) ;; *) echo "bad w $w"; exit 1;; esac
  python3 find_plan.py $k $w $V > plans/${k}_c$w.json
  K=$k W=$w SUBP=$SUBP python3 - <<'PY'
import json, os
k, w, sp = os.environ["K"], int(os.environ["W"]), int(os.environ["SUBP"])
p = json.load(open(f"plans/{k}_c{w}.json"))
cuts = [t for t in p["cuts"] if 9 < t + 1 < sp]
body = {"kernel": k, "count": w, "lanes": 0, "entry": 9, "end": sp, "cuts": cuts,
        "rounds": [[0] * w] + [[min(i + 1, 24)] * w for i in range(len(cuts))] + [[24] * w]}
json.dump(body, open(f"plans/{k}_b{w}.json", "w"))
PY
  rm -rf /root/kt/lean/Keccaktree/Kernels/K320/$ns/GenB$w
  KT320=1 PLAN=plans/${k}_b$w.json OUTDIR=Keccaktree/Kernels/K320/$ns/GenB$w GEN=GenB$w NS=K320.$ns.GenB$w PROG_NS=K320.$pns ISA=Riscv \
    ISA_EXPR="(Riscv.isa $V)" BATCH=1 SEG=1 START_CTL=286 END_CTL=${END_CTL:-261,266,267,273,286} FORBID_CTL=268 \
    WRITE_OK="fun p => p.1 == 2 && decide (0 ≤ p.2) && decide (p.2 < $((5 * w)))" MOVES=268:268 \
    python3 gen_plan_proof.py $k K320.$ns $w $V > plans/gen_${k}_b$w.log 2>&1 || { echo "GenB$w FAILED"; tail -5 plans/gen_${k}_b$w.log; }
  echo "GenB$w: $(grep "control words" plans/gen_${k}_b$w.log | cut -c1-160) warnings=$(grep -c WARNING plans/gen_${k}_b$w.log)"
done
