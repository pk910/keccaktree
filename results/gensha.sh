#!/bin/bash
# Refresh results/gen_sha256.txt for the generated segment dirs present in lean/Keccaktree/Kernels
# (deterministic tar of each dir); lines of dirs that are not present are kept as they are.
cd "$(dirname "$0")/../lean/Keccaktree/Kernels"
out=../../../results/gen_sha256.txt; tmp=$(mktemp -p ../../../results)
for d in */Gen*/; do d=${d%/}
  echo "$d $(ls $d | wc -l) $(tar --sort=name --mtime=@0 --owner=0 --group=0 --numeric-owner --mode=a=r,u+w,a+X --format=gnu -cf - $d | sha256sum | cut -d' ' -f1)"
done > $tmp
ns=$(cut -d/ -f1 $tmp | sort -u | tr '\n' '|'); ns=${ns%|}
{ grep -vE "^($ns)/" $out; cat $tmp; } | sort > $out.new; mv $out.new $out; rm $tmp
