#!/bin/bash
# Re-import one kernel from the shipped library and rebuild its proofs (every count, then in place).
#
#   ./reprove.sh <kernel> [P]        e.g. ./reprove.sh sha3_x3 2 ; ./reprove.sh avx2_x9 2
#
# Steps: import_lib.py import (Program.lean from lib/<platform>/libkeccaktree.a), kttool, the generated
# segment proofs (Kernels/<Ns>/Gen*, not committed), the glue (All.lean / Lib.lean), the in-place
# summaries and InPlaceAll.lean, with at most P slice modules in one go.  Run it inside a memory cap,
# e.g. `systemd-run --user --scope -p MemoryMax=28G ./reprove.sh neon_x3 1`: one slice of a three-node
# AArch64 kernel or of avx2_x9/x10 needs 10-25 GB.  Kernels covered: the AArch64 kernels and the x86
# kernels with a generated every-count proof (x86_glue.py); x86_x1 and RISC-V have their own drivers
# (notes/x86.md, notes/rv.md, notes/rvu.md).
set -e
cd "$(dirname "$0")"
k=$1; P=${2:-2}
export LAKE=${LAKE:-$(command -v lake)}
ns=$(python3 -c "import import_lib, sys; print(import_lib.KERNELS[sys.argv[1]][4])" "$k")
isa=$(python3 -c "import import_lib, sys; print(import_lib.KERNELS[sys.argv[1]][1])" "$k")
trunc() { find .lake/build/ir/Keccaktree/Kernels/$ns -name '*.c' -size +64k -exec truncate -s 0 {} + 2>/dev/null || true; }
err() { grep -E -A30 "^error|✖|Traceback" | cut -c1-600 | head -200; }
echo "=== $k ($ns, $isa) $(date '+%F %T')"
python3 import_lib.py import "$k"
$LAKE build kttool 2>&1 | tail -1
case $isa in
arm)
  if [ "$k" = scalar_x1 ]; then ./gen_segments_scalar_x1.sh build "$P"
  else python3 gen_segments_arm.py "$k" build "$P"; python3 gen_all_arm.py "$k"; fi
  $LAKE build Keccaktree.Kernels.$ns.All 2>&1 | err
  if [ "$k" != scalar_x1 ]; then
    $LAKE build Keccaktree.Asm.ArmAliasTrace 2>&1 | tail -1
    python3 gen_inplace.py $ns $(cd Keccaktree/Kernels/$ns && ls -d Gen* | tr '\n' ' ') --eval | tail -3
    python3 gen_inplace_arm.py "$k"
  fi
  $LAKE build Keccaktree.Kernels.$ns.InPlaceAll 2>&1 | err
  ;;
x86)
  python3 x86_all.py analyze "$k" | tail -3
  python3 x86_all.py gen "$k" | tail -20
  # small segments first, the body and the batch exits last
  order=$(for g in Keccaktree/Kernels/$ns/Gen*; do echo "$(ls $g/Slice*.lean | wc -l) $(basename $g)"; done | sort -n | awk '{print $2}' | tr '\n' ' ')
  ( while sleep 300; do trunc; done ) & TR=$!
  ./build_seg.sh $ns "$P" $order
  kill $TR
  python3 x86_glue.py "$k" | tail -3
  $LAKE build Keccaktree.Kernels.$ns.Lib 2>&1 | err
  $LAKE build Keccaktree.Asm.AliasTrace Keccaktree.Asm.X86AccFr Keccaktree.Asm.X86AnnAl 2>&1 | tail -1
  ./inplace_x86k.sh $ns "$k" 2>&1 | err
  ;;
*) echo "no driver for $isa here"; exit 2 ;;
esac
trunc
echo "=== $k done $(date '+%F %T')"
