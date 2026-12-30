#!/usr/bin/env python3
"""gen_inplace_rvv.py for the keccak320 RVV twins (80-byte nodes = 10 words, 40-byte digests = 5 words):
emit Keccaktree/Kernels/K320/<Ns>/InPlaceAll.lean from gen_all_k320_rvv.py's All.lean (same arguments):

    gen_inplace_k320_rvv.py <kernel> <Ns> <ProgNs> <V> <s> <L>
      e.g. k320_rvv_zvkb_v2 RvvZvkbV2 RvvZvkb 2 252 3170   /   k320_rvv_v2 RvvV2 Rvv 2 396 5778
    after the footprint summaries: gen_inplace_k320.py K320.<Ns> GenB1 .. GenB<V> --prog K320.<ProgNs> --eval --split

Runs lean/gen_inplace_rvv.py with counted textual substitutions (gen_inplace_rvv.py itself is not modified):
the kernel directory and namespaces under K320; the in-place bound in output words `5(off+j)` (was `4(off+j)`),
the pointers `80·`/`40·` (was `64·`/`32·`); the head of a batch is three steps (`mv t3, a2; beqz a7; vsetvli`,
`K320.RvvCommon.run_head` with `prog_7 prog_8 prog_12`, state `H3`; keccak256: four steps, `H4`), so a batch is
`3 + L + 2` steps; the statement layer `K320.Library`, `K320.LibRv`, `K320.LibRvAl` (Asm/K320/RiscvAliasTrace).
Every substitution must apply exactly the stated number of times."""
import os, sys
root = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(root, 'gen_inplace_rvv.py')).read()
SUBS = [
    ("os.path.join(root, 'Keccaktree', 'Kernels', ns)", "os.path.join(root, 'Keccaktree', 'Kernels', 'K320', ns)", 1),
    ('P = L + 6  # steps per batch', 'P = L + 5  # steps per batch', 1),
    ('32 * ((off + j', '40 * ((off + j', 4),
    ('64 * ((off + j', '80 * ((off + j', 4),
    ('64 * (off + c)', '80 * (off + c)', 5),
    ('4 * ((off + j : Nat) : Int)', '5 * ((off + j : Nat) : Int)', 12),
    ('4 * w', '5 * w', 4),
    ('4 * min (c - j)', '5 * min (c - j)', 2),
    ('4 * ((off + c : Nat) : Int)', '5 * ((off + c : Nat) : Int)', 4),
    ('4 * ((off + (j', '5 * ((off + (j', 1),
    ('4 * (off : Int)', '5 * (off : Int)', 2),
    ('4 * ((off + count', '5 * ((off + count', 1),
    ('4(off + j', '5(off + j', 3),
    ('4(off+j', '5(off+j', 2),
    ('4(off + c)', '5(off + c)', 1),
    ('4·(off', '5·(off', 1),
    ('4·off', '5·off', 1),
    ('prog_7 prog_8 prog_12 prog_13 S', 'prog_7 prog_8 prog_12 S', 1),
    ('H4', 'H3', 4),
    ('hrun4 : RV.run rodata prog 4 S', 'hrun4 : RV.run rodata prog 3 S', 1),
    ('have aH : AR 4 (', 'have aH : AR 3 (', 1),
    ('acc_quietWithin {V} rodata prog 4 [7]', 'acc_quietWithin {V} rodata prog 3 [7]', 1),
    ('{P} = 4 + GenB{w}.segLen + 2', '{P} = 3 + GenB{w}.segLen + 2', 2),
    ('keccaktree_keccak256_', 'keccaktree_keccak320_', 1),
    ('import Keccaktree.Kernels.{ns}.All\nimport Keccaktree.Kernels.RiscvAccSt\n',
     'import Keccaktree.Kernels.K320.{ns}.All\nimport Keccaktree.Kernels.RiscvAccSt\nimport Keccaktree.Asm.K320.RiscvAliasTrace\n', 1),
    ("f'import Keccaktree.Kernels.{ns}.InPlace.GenB{w}\\n'", "f'import Keccaktree.Kernels.K320.{ns}.InPlace.GenB{w}\\n'", 1),
    ('namespace Keccaktree.Kernels.{ns}.InPlaceAll', 'namespace Keccaktree.Kernels.K320.{ns}.InPlaceAll', 1),
    ('end Keccaktree.Kernels.{ns}.InPlaceAll', 'end Keccaktree.Kernels.K320.{ns}.InPlaceAll', 1),
    ('Keccaktree.Kernels.RiscvCommon Keccaktree.Kernels.RvvCommon', 'Keccaktree.Kernels.K320.RvvBase Keccaktree.Kernels.K320.RvvCommon', 1),
    ('Keccaktree.Kernels.RiscvAccSt Keccaktree.Kernels.{ns}.All', 'Keccaktree.Kernels.RiscvAccSt Keccaktree.Kernels.K320.{ns}.All', 1),
    ('open Keccaktree.Kernels.{pns} (prog rodata)', 'open Keccaktree.Kernels.K320.{pns} (prog rodata)', 1),
    (r"r'def kernel : Library\.KernelThm RV LibTable\.EntryRv Digest :=\n  LibRv\.mkKernelRv (.*?)norm_thm\n'",
     r"r'def kernel : Keccaktree\.Asm\.K320\.Library\.KernelThm RV Keccaktree\.Asm\.K320\.LibTable\.EntryRv Digest :=\n  Keccaktree\.Asm\.K320\.LibRv\.mkKernelRv (.*?)norm_thm\n'", 1),
    (r"r'theorem norm_thm : LibRv\.NormThmRv \d+", r"r'theorem norm_thm : Keccaktree\.Asm\.K320\.LibRv\.NormThmRv \d+", 1),
    ('LibRvAl.', 'K320.LibRvAl.', 5),
    ('def kernelAl : Library.KernelThm', 'def kernelAl : K320.Library.KernelThm', 1),
]
for old, new, n in SUBS:
    c = src.count(old)
    if c != n:
        sys.exit('gen_inplace_rvv.py: %r occurs %d times, expected %d' % (old, c, n))
    src = src.replace(old, new)
exec(compile(src, os.path.join(root, 'gen_inplace_rvv.py'), 'exec'),
     {'__name__': '__main__', '__file__': os.path.join(root, 'gen_inplace_rvv.py')})
