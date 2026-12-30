#!/bin/bash
# Prove one kernel of lib/windows_amd64 (Win64 calling convention), every count and in place:
#
#   ./reprove_win.sh <kernel> [stage]      e.g. ./reprove_win.sh avx2_x2 ; ./reprove_win.sh avx2_x4 glue
#
# The Win64 analogue of reprove.sh (x86 branch).  Stages (each skipped if its result exists; a stage name runs
# from that stage on): analyze, gen, slices, glue, lib, inplace, ax.
#   analyze  x86_all.py analyze win_<k>            -> plans/win_<k>_all.json
#   gen      x86_all.py gen win_<k>                -> Kernels/Win/<Dir>/Gen*  (WINDOW_ALL=1 for avx512_x9/x9d)
#   slices   vm/rebuild_win.py --no-lib            (one lake build per slice, admitted by estimated memory)
#   glue     x86_glue.py win_<k>                   -> Kernels/Win/<Dir>/{All,Lib}.lean
#   lib      lake build ...Win.<Dir>.Lib
#   inplace  gen_inplace.py --eval --split, x86_glue_al.py win_<k>, vm/rebuild_win.py (S modules, InPlaceAll)
#   ax       #print axioms of Lib.kernel and InPlaceAll.kernelAl -> vm/win/ax/out_Win_<Dir>.txt
# Run it inside a memory cap (the builds must stay under ~20 GB while the Linux rebuild runs):
#   systemd-run --unit=ktw-<k> -p MemoryMax=20G -p OOMPolicy=continue -E PATH=/root/.elan/bin:/usr/bin:/bin \
#     -E HOME=/root --working-directory=$PWD ./reprove_win.sh <k>
# x86_x1 has its own driver (gen_segments_win_x86_x1.sh, mk_win_x86_x1.py); avx2_hybrid is proved by hand.
cd "$(dirname "$0")"
k=$1; from=${2:-analyze}
ns=$(python3 -c "import x86_all, sys; print(x86_all.DIRS[sys.argv[1]])" "$k") || exit 2
D=Keccaktree/Kernels/Win/$ns; M=Keccaktree.Kernels.Win.$ns
L=vm/win/log_$k; mkdir -p vm/win/ax
order=(analyze gen slices glue lib inplace ax)
go=0
say() { echo "$(date '+%m-%d %H:%M:%S') $k: $*" | tee -a $L.txt; }
want() { [ "$from" = "$1" ] && go=1; [ $go = 1 ]; }
fail() { say "FAILED at $1"; exit 1; }
if want analyze && [ ! -s plans/win_${k}_all.json ]; then
  say analyze; python3 x86_all.py analyze win_$k > $L.analyze 2>&1 || fail analyze
fi
if want gen && ! grep -q '"segments"' plans/win_${k}_all.json; then
  say gen
  case $k in avx512_x9|avx512_x9d) export WINDOW_ALL=1 ;; esac
  python3 x86_all.py gen win_$k > $L.gen 2>&1 || fail gen
fi
if want slices; then
  say slices
  python3 vm/rebuild_win.py vm/win_$k.tsv $ns --root Keccaktree.Kernels.Win --no-lib
  tail -1 vm/win_$k.log | grep -q ' 0 failed' || fail slices
  tail -1 vm/win_$k.log | grep -q ' 0 blocked' || fail slices
fi
if want glue; then
  say glue; python3 x86_glue.py win_$k > $L.glue 2>&1 || fail glue
fi
if want lib; then
  say lib
  /usr/bin/time -f "peak %M KB, %e s" lake build $M.Lib > $L.lib 2>&1 || fail lib
fi
if want inplace; then
  say inplace
  segs=$(cd $D && ls -d Gen* | tr '\n' ' ')
  python3 gen_inplace.py Win.$ns $segs --eval --split > $L.ipgen 2>&1 || fail ipgen
  python3 x86_glue_al.py win_$k > $L.ipglue 2>&1 || fail ipglue
  python3 vm/rebuild_win.py vm/win_$k.tsv $ns --root Keccaktree.Kernels.Win
  tail -1 vm/win_$k.log | grep -q ' 0 failed' || fail inplace
  tail -1 vm/win_$k.log | grep -q ' 0 blocked' || fail inplace
fi
if want ax; then
  say ax
  printf 'import %s.InPlaceAll\n#print axioms %s.All.norm_thm\n#print axioms %s.Lib.kernel\n#print axioms %s.InPlaceAll.access_thm\n#print axioms %s.InPlaceAll.kernelAl\n' $M $M $M $M $M > vm/win/ax/Ax_$ns.lean
  lake env lean vm/win/ax/Ax_$ns.lean > vm/win/ax/out_Win_$ns.txt 2>&1; echo "AX_RC=$?" >> vm/win/ax/out_Win_$ns.txt
  python3 axsum.py vm/win/ax/out_Win_$ns.txt >> $L.txt 2>&1 || fail ax
fi
say done
