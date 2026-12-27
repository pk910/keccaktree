#!/bin/bash
# keccak320 two-node twin in place (after vm_k320b_twin.sh; run inside a memory-capped unit).
#   vm_k320b_inplace.sh <kernel: sha3_x2|neon_x2> <Ns: Sha3X2|NeonX2>
cd "$(dirname "$0")"
. .work/env.sh 2>/dev/null || export PATH=/usr/local/bin:$PATH
k=$1; ns=$2
D=Keccaktree/Kernels/K320/$ns; L=.lake/build/lib/lean/$D
st() { echo "### $(date -u '+%F %T') $*"; }
[ -f .lake/build/lib/lean/Keccaktree/Asm/K320/ArmAliasTrace.olean ] || { st "K320 in-place layer not built"; exit 1; }
st "footprint summaries"
python3 gen_inplace_k320.py K320.$ns GenSE1 GenSH GenSHa GenSHb GenSHc GenSBe GenSBo GenSX --eval | tail -3
python3 gen_inplace_arm_k320.py k320_$k
st InPlaceAll
lake build Keccaktree.Kernels.K320.$ns.InPlaceAll 2>&1 | grep -E -A40 "^error|✖|Build completed" | cut -c1-700 | head -300
[ -f $L/InPlaceAll.olean ] || { st "InPlaceAll failed"; exit 1; }
st axioms
lake env lean vm/ax_k320_${k}_inplace.lean > vm/out_k320_${k}_inplace.txt 2>&1
python3 axsum.py vm/out_k320_${k}_inplace.txt
st "done rc=$?"
