#!/bin/bash
# keccak320 three-node twin on the build VM: segments, every-count proof, axioms, then in place and its axioms
# (run inside a memory-capped unit).
#   vm_k320c_twin.sh <kernel: sha3_x3|sha3_x3r|sha3_x3u|sha3_x3s|neon_x3> <Ns> <P> [nogen]
cd "$(dirname "$0")"
export PATH=/usr/local/bin:$PATH
k=$1; ns=$2; P=${3:-1}
D=Keccaktree/Kernels/K320/$ns; L=.lake/build/lib/lean/$D
st() { echo "### $(date -u '+%F %T') $*"; }
if [ "$4" != nogen ]; then
  st generate
  python3 gen_segments_arm_k320.py k320_$k || { st "generation failed"; exit 1; }
  grep -h "^move paths" plans/gen_k320_${k}_GenSB.log | cut -c1-200
fi
python3 gen_all_arm_k320.py k320_$k || { st "All.lean render failed"; exit 1; }
[ -f $L/../ArmFlags3.olean ] || python3 gen_all_arm_k320.py --k320-flags3
lake build Keccaktree.Kernels.K320.ArmFlags3 2>&1 | grep -E -A20 "^error|✖" | head -40
for g in GenSX GenSE1 GenSB; do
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
A=Keccaktree.Kernels.K320.$ns
printf 'import %s.All\n#print axioms %s.All.all\n#print axioms %s.All.norm_thm\n#print axioms %s.All.kernel\n#check @%s.All.all\n#check @%s.All.kernel\n' $A $A $A $A $A $A > vm/ax_k320_$k.lean
lake env lean vm/ax_k320_$k.lean > vm/out_k320_$k.txt 2>&1
python3 axsum.py vm/out_k320_$k.txt
st "every count done"
[ -f .lake/build/lib/lean/Keccaktree/Asm/K320/ArmAliasTrace.olean ] || { st "K320 in-place layer not built"; exit 1; }
st "footprint summaries"
python3 gen_inplace_k320.py K320.$ns GenSE1 GenSB GenSX --eval | tail -3
python3 gen_inplace_arm_k320.py k320_$k || { st "InPlaceAll render failed"; exit 1; }
st InPlaceAll
lake build Keccaktree.Kernels.K320.$ns.InPlaceAll 2>&1 | grep -E -A40 "^error|✖|Build completed" | cut -c1-700 | head -300
[ -f $L/InPlaceAll.olean ] || { st "InPlaceAll failed"; exit 1; }
st axioms
printf 'import %s.InPlaceAll\n#print axioms %s.All.all\n#print axioms %s.All.norm_thm\n#print axioms %s.All.kernel\n#print axioms %s.InPlaceAll.access_all\n#print axioms %s.InPlaceAll.access_thm\n#print axioms %s.InPlaceAll.kernelAl\n#check @%s.InPlaceAll.access_thm\n#check @%s.InPlaceAll.kernelAl\n' $A $A $A $A $A $A $A $A $A > vm/ax_k320_${k}_inplace.lean
lake env lean vm/ax_k320_${k}_inplace.lean > vm/out_k320_${k}_inplace.txt 2>&1
python3 axsum.py vm/out_k320_${k}_inplace.txt
st "done"
