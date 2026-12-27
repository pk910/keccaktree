#!/bin/bash
# keccak320 two-node twin on the build VM: segments, every-count proof, axioms (run inside a memory-capped unit).
#   vm_k320b_twin.sh <kernel: sha3_x2|neon_x2> <Ns: Sha3X2|NeonX2> <P> [nogen]
cd "$(dirname "$0")"
. .work/env.sh 2>/dev/null || export PATH=/usr/local/bin:$PATH
k=$1; ns=$2; P=${3:-2}
D=Keccaktree/Kernels/K320/$ns; L=.lake/build/lib/lean/$D
st() { echo "### $(date -u '+%F %T') $*"; }
if [ "$4" != nogen ]; then
  st generate
  python3 gen_segments_arm_k320.py k320_$k || { st "generation failed"; exit 1; }
fi
python3 gen_all_arm_k320.py k320_$k
python3 gen_all_arm_k320.py --k320-flags
for g in GenSX GenSE1 GenSH GenSHa GenSHb GenSHc GenSBo GenSBe; do
  n=$(ls $D/$g/Slice*.lean | wc -l)
  for p in $P 1; do
    ./build_plan.sh K320.$ns $g $n $p 2>&1 | grep -v "no such file\|build failed"
    miss=0; for i in $(seq 0 $((n-1))); do [ -f $L/$g/Slice$i.olean ] || miss=$((miss+1)); done
    [ $miss = 0 ] && break
    st "$g: $miss slices missing after P=$p"
  done
  [ $miss = 0 ] || { st "$g: slices failed"; exit 1; }
  lake build Keccaktree.Kernels.K320.$ns.$g.Seg 2>&1 | grep -E -A20 "error|Built Keccaktree.Kernels.K320.$ns.$g.Seg" | cut -c1-400 | head -60
  [ -f $L/$g/Seg.olean ] || { st "$g: Seg failed"; exit 1; }
  find .lake/build/ir/$D -name '*.c' -size +64k -exec truncate -s 0 {} + 2>/dev/null
done
st All
lake build Keccaktree.Kernels.K320.$ns.All 2>&1 | grep -E -A40 "^error|✖|Build completed" | cut -c1-700 | head -300
[ -f $L/All.olean ] || { st "All failed"; exit 1; }
st axioms
lake env lean vm/ax_k320_$k.lean > vm/out_k320_$k.txt 2>&1
python3 axsum.py vm/out_k320_$k.txt
st "done rc=$?"
