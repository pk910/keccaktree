#!/bin/bash
# Build the segments and the glue of a keccak320 two-node twin (run inside a memory-capped systemd unit):
#   vm_k320b_build.sh <Ns: Sha3X2|NeonX2> <P> [segments...]     (default: all eight, small ones first, then All)
cd "$(dirname "$0")"
ns=$1; P=${2:-2}; shift; shift
segs=${*:-GenSX GenSE1 GenSH GenSHa GenSHb GenSHc GenSBo GenSBe}
for g in $segs; do
  k=$(ls Keccaktree/Kernels/K320/$ns/$g/Slice*.lean | wc -l)
  ./build_plan.sh K320.$ns $g $k $P
  lake build Keccaktree.Kernels.K320.$ns.$g.Seg 2>&1 | grep -E "error|Built Keccaktree.Kernels.K320.$ns.$g.Seg" | cut -c1-300
done
if [ -z "$NOALL" ]; then
  lake build Keccaktree.Kernels.K320.$ns.All 2>&1 | grep -E -A30 "^error|✖|Built Keccaktree.Kernels.K320.$ns.All" | cut -c1-600 | head -200
fi
find .lake/build/ir/Keccaktree/Kernels/K320/$ns -name '*.c' -size +64k -exec truncate -s 0 {} + 2>/dev/null
echo "=== $ns done $(date '+%F %T')"
