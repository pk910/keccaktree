#!/bin/bash
# Differential tests, x86-64: generate, translate, build harness + difftool, run, compare.
#   run_x86.sh <work dir> <seed> [states_per_instr] [per_template]
# KOBJ: directories with the kernel objects (space separated; ELF and COFF), default: the objects of
# lib/linux_amd64 and lib/windows_amd64 (keccak256 and keccak320) extracted under <work dir>/kobj.
set -e
HERE=$(cd "$(dirname "$0")" && pwd)
LEAN=$(dirname "$HERE")
WD=$1; SEED=$2; NS=${3:-2}; NT=${4:-40}
SDE=${SDE:-$(ls -d /root/sde/sde-external-*/sde64 2>/dev/null | tail -1)}
mkdir -p "$WD"
if [ -z "$KOBJ" ]; then
  for p in linux windows; do
    mkdir -p "$WD/kobj/$p"; (cd "$WD/kobj/$p" && ar x "$LEAN/../lib/${p}_amd64/libkeccaktree.a")
  done
  KOBJ="$WD/kobj/linux $WD/kobj/windows"
fi
for d in $KOBJ; do for o in $d/keccak{256,320}_{x86,avx}*.o*; do
  [ -e "$o" ] && objdump -d -r --no-show-raw-insn -M intel "$o"; done; done > "$WD/kernels.dis"
python3 "$HERE/x86gen.py" "$WD/kernels.dis" "$WD" "$SEED" "$NS" "$NT"
for set in avx2 avx512; do
  D=$WD/$set
  gcc -c "$D/cases.S" -o "$D/cases.o"
  gcc -c "$D/table.S" -o "$D/table.o"
  if [ $set = avx2 ]; then M=X86Avx2; DEF=; else M=X86Avx512; DEF=-DAVX512; fi
  python3 "$HERE/mkcases.py" x86 "$D/cases.o" $M "$LEAN/Tools/DiffCases/$M.lean" "$D/instrs.json"
  gcc -O1 -no-pie $DEF "$HERE/harness.c" "$HERE/tramp_x86.S" "$D/cases.o" "$D/table.o" -o "$D/harness"
done
cd "$HERE" && python3 mkall.py ${EXTRA_SETS} x86-avx2=X86Avx2:x86 x86-avx512=X86Avx512:x86
cd "$LEAN" && systemd-run --scope -q -p MemoryMax=20G lake build difftool 2>&1 | tail -3
"$WD/avx2/harness" < "$WD/avx2/states.txt" > "$WD/avx2/hw.txt"
"$SDE" -spr -- "$WD/avx512/harness" < "$WD/avx512/states.txt" > "$WD/avx512/hw.txt"
for set in avx2 avx512; do
  # rdpid / cpuid: the model's oracle gets the hardware's results (oracle.py)
  python3 "$HERE/oracle.py" "$WD/$set"
  "$LEAN/.lake/build/bin/difftool" x86-$set < "$WD/$set/states_model.txt" > "$WD/$set/model.txt"
done
python3 "$HERE/compare.py" x86 "$WD/avx2" 4 16
python3 "$HERE/compare.py" x86 "$WD/avx512" 8 32
