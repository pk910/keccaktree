#!/bin/bash
# keccak320 RVV twins, misaligned (bounce) path: the batch bodies Keccaktree/Kernels/K320/<Ns>/GenM<w>
# (the analogue of gen_segments_rvvu.sh).  GenM<w> = from instruction 28 `mv a3, sp` (then the two strided
# segment loads `vlsseg8e64 v0, (a3), a6; addi a3, a3, 64; vlsseg2e64 v8, (a3), a6` from the bounce buffer)
# to the `li a6, 40` after the rounds (instruction END: 380 rvv, 236 rvv_zvkb; exclusive), in the count-w run
# with the input at byte 1 (KT_MIS=1,0).  The positions depend on w (the input copy loop 20..26 runs one or
# two passes in the deterministic model), so they are read off the scan.  Input: the bounce buffer (stack
# words, INV0=mem3); output: the digest lanes in v0..v4 (INVK=regs); the pointers, the count and a7 are kept
# (moves), never control words, so the body does not depend on the misalignment; control words at the
# start: sp, t0 = vl, a6 = 80 (the stride, set at instruction 13 before the copy loop), t5.  The body has no
# `vsetvli` and no e8 instruction: it runs the same in `Riscv.isaChB`.
# Usage: gen_segments_k320_rvvu.sh <kernel> <Ns> <ProgNs> <VLMAX> <end_instr> [w ...]
set -e
cd "$(dirname "$0")"
k=$1; ns=$2; pns=$3; V=$4; EI=$5; shift 5
WS=${*:-$(seq 1 $V)}
case "$ns" in RvvV2|RvvV4|RvvV8|RvvZvkbV2|RvvZvkbV4|RvvZvkbV8) ;; *) echo "bad Ns $ns"; exit 1;; esac
mkdir -p plans
export KT_MIS=1,0
for w in $WS; do
  case "$w" in 1|2|3|4|5|6|7|8) ;; *) echo "bad w $w"; exit 1;; esac
  python3 find_plan.py $k $w $V > plans/${k}_m_c$w.json
  set -- $(.lake/build/bin/kttool scan $k $w 200000 $V 2>/dev/null | awk -v e=$EI "\$2==28 {a=\$1} \$2==e {b=\$1} END {print a, b}")
  SP=$1; EP=$2
  K=$k W=$w SP=$SP EP=$EP python3 - <<'PY'
import json, os
k, w, sp, ep = os.environ["K"], int(os.environ["W"]), int(os.environ["SP"]), int(os.environ["EP"])
p = json.load(open(f"plans/{k}_m_c{w}.json"))
cuts = [t for t in p["cuts"] if sp < t + 1 < ep]
body = {"kernel": k, "count": w, "lanes": 0, "entry": sp, "end": ep, "cuts": cuts,
        "rounds": [[0] * w] + [[min(i + 1, 24)] * w for i in range(len(cuts))] + [[24] * w]}
json.dump(body, open(f"plans/{k}_m{w}.json", "w"))
PY
  rm -rf /root/kt/lean/Keccaktree/Kernels/K320/$ns/GenM$w
  KT320=1 PLAN=plans/${k}_m$w.json OUTDIR=Keccaktree/Kernels/K320/$ns/GenM$w GEN=GenM$w NS=K320.$ns.GenM$w PROG_NS=K320.$pns ISA=Riscv \
    ISA_EXPR="(Riscv.isa $V)" BATCH=1 SEG=1 START_CTL=286,272 END_CTL=258,261,286 FORBID_CTL=266,267,268,273 \
    WRITE_OK="fun _ => false" MOVES=266:266,267:267,268:268,273:273 INV0=mem3 INVK=regs NO_RC_MID=1 \
    python3 gen_plan_proof.py $k K320.$ns $w $V > plans/gen_${k}_m$w.log 2>&1 || { echo "GenM$w FAILED"; tail -5 plans/gen_${k}_m$w.log; }
  echo "GenM$w [$SP,$EP): $(grep "control words" plans/gen_${k}_m$w.log | cut -c1-160) warnings=$(grep -c WARNING plans/gen_${k}_m$w.log)"
done
