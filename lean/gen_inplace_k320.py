#!/usr/bin/env python3
"""gen_inplace.py for a kernel in a nested namespace (the keccak320 twins, `Kernels/K320/<Ns>`).

    gen_inplace_k320.py K320.ScalarX1 GenSE1 GenSB GenSX --eval

gen_inplace.py takes the kernel's namespace `<K>` and uses it both as the Lean namespace
(`Keccaktree.Kernels.<K>`) and as the directory (`Keccaktree/Kernels/<K>`).  This wrapper runs the same
program with the one line that builds the directory changed to split a dotted namespace into path
components (`K320.ScalarX1` -> `Keccaktree/Kernels/K320/ScalarX1`); everything else (the summaries, the
`decide +kernel` statements, the options) is gen_inplace.py, unmodified.  The footprint summaries do not
depend on the node size: they are computed by `#eval` from the generated slice certificates."""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, 'gen_inplace.py')).read()
OLD = "base = os.path.join(root, 'Keccaktree', 'Kernels', K)\n"
NEW = "base = os.path.join(root, 'Keccaktree', 'Kernels', *K.split('.'))\n"
if src.count(OLD) != 1:
    raise SystemExit('gen_inplace.py: the directory line occurs %d times, expected 1' % src.count(OLD))
G = {'__name__': '__main__', '__file__': os.path.join(HERE, 'gen_inplace.py')}
exec(compile(src.replace(OLD, NEW), os.path.join(HERE, 'gen_inplace.py'), 'exec'), G)
