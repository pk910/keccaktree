#!/usr/bin/env python3
"""gen_inplace.py for a kernel in a sub-namespace (the keccak320 twins: `K320.Rv64X1`, `K320.ZbbX1`):
the kernel argument is the dotted module path below `Keccaktree.Kernels`; the directory is the same with `/`.

    gen_inplace_k320.py K320.Rv64X1 GenSE GenSI GenSC GenSX --eval --split

Runs lean/gen_inplace.py unchanged except for the one line that maps the kernel name to its directory
(counted substitution; gen_inplace.py itself is not modified)."""
import os, sys
root = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(root, 'gen_inplace.py')).read()
old = "base = os.path.join(root, 'Keccaktree', 'Kernels', K)"
if src.count(old) != 1:
    sys.exit('gen_inplace.py: the kernel directory line occurs %d times' % src.count(old))
src = src.replace(old, "base = os.path.join(root, 'Keccaktree', 'Kernels', *K.split('.'))")
exec(compile(src, os.path.join(root, 'gen_inplace.py'), 'exec'), {'__name__': '__main__', '__file__': os.path.join(root, 'gen_inplace.py')})
