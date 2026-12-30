#!/usr/bin/env python3
"""One-time in-place patch: the KT320 switch (keccak320 twins `k320_<k>`) of x86_glue_al.py (in place).
As k320_patch_x86gen.py: counted exact replacements on the live file, nothing written unless all apply; with
KT320 unset the patched script's output is unchanged.   k320_patch_x86gen_al.py [dir]"""
import os, sys
D = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__))
p = os.path.join(D, 'x86_glue_al.py')
t = open(p).read()
if 'K320 = bool' in t:
    raise SystemExit('already patched')
subs = [
    ("SYM = lambda k: f'keccaktree_keccak256_{k}'\n",
     "# KT320=1: a keccak320 twin (kernel `k320_<k>`), as in x86_glue.py: 80-byte nodes, 40-byte digests, the in-place\n"
     "# layer of Asm/K320 (mk_k320_inplace.py, mk_k320_x86.py).  Default: unchanged output.\n"
     "K320 = bool(os.environ.get('KT320'))\n"
     "NB, DB, IW, OW = (80, 40, 10, 5) if K320 else (64, 32, 8, 4)   # node / digest bytes, input / digest words\n"
     "SYM = lambda k: f'keccaktree_keccak{320 if K320 else 256}_{k}'\n", 1),
    ("                                        ('X86K', 'LibX86', 'LibAlias', '', 'EntryX86', 'EntryAlX86'))\n",
     "                                        ('X86K', 'LibX86', 'LibAlias', '', 'EntryX86', 'EntryAlX86'))\n"
     "    assert K320 == X.is_k320(kernel), 'KT320=1 goes with a k320_<k> kernel name'\n"
     "    AQ = 'K320.' if K320 else ''\n"
     "    if K320: KNS, LNS, ANS, kb = 'K320.' + KNS, 'K320.' + LNS, 'K320.' + ANS, X.k256(kernel)\n", 1),
    ("import Keccaktree.Asm.X86AccFr{WSUF}\n", "import Keccaktree.Asm.{AQ}X86AccFr{WSUF}\n", 1),
    ("{'import Keccaktree.Asm.X86AnnAl' + WSUF + chr(10) if ann else ''}", "{'import Keccaktree.Asm.' + AQ + 'X86AnnAl' + WSUF + chr(10) if ann else ''}", 1),
    ("        B = '4 * ((off + done : Nat) : Int)'\n", "        B = f'{OW} * ((off + done : Nat) : Int)'\n", 2),
    ("        Bf = f'{B} + {4 * h}'\n", "        Bf = f'{B} + {OW * h}'\n", 1),
    (" 64 * ", " {NB} * ", 9),
    ("            bK = ptr_off(gdK[RI_]) // 64\n            assert ptr_off(gdK[RO_]) == 32 * bK\n",
     "            bK = ptr_off(gdK[RI_]) // NB\n            assert ptr_off(gdK[RO_]) == DB * bK\n", 1),
    ("bound `4(off + done)`, which ends", "bound `{OW}(off + done)`, which ends", 1),
    ("({B}) ({B} + {4 * N})", "({B}) ({B} + {OW * N})", 2),
    ("B, B + ' + ' + str(4 * N))}", "B, B + ' + ' + str(OW * N))}", 1),
    ("(off_ + (64 if r == 1 else 32) * dn)", "(off_ + (NB if r == 1 else DB) * dn)", 1),
    ("    BN = lambda e: f'4 * ((off + {e} : Nat) : Int)'\n", "    BN = lambda e: f'{OW} * ((off + {e} : Nat) : Int)'\n", 1),
    ("'4 * (off : Int)', '4 * (off : Int)')}", "f'{OW} * (off : Int)', f'{OW} * (off : Int)')}", 1),
    ("(4 * (off : Int))", "({OW} * (off : Int))", 3),
    ("    mk = re.search(r'def kernel : Library\\.KernelThm X86\\.isa ' + ENT_T",
     "    mk = re.search(r'def kernel : ' + re.escape(AQ) + r'Library\\.KernelThm X86\\.isa ' + ENT_T", 1),
    ("def kernelAl : Library.KernelThm X86.isaAl {EAL_T} {LNS}.Digest :=", "def kernelAl : {AQ}Library.KernelThm X86.isaAl {EAL_T} {LNS}.Digest :=", 1),
]
for old, new, n in subs:
    c = t.count(old)
    if c != n:
        raise SystemExit('%r occurs %d times, expected %d' % (old[:90], c, n))
    t = t.replace(old, new)
open(p, 'w').write(t)
print('x86_glue_al.py : patched')
