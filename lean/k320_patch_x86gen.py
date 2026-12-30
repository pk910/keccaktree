#!/usr/bin/env python3
"""One-time in-place patch: the KT320 switch (keccak320 twins `k320_<k>`) of x86_all.py and x86_glue.py.
Counted exact replacements on the live files (another agent edits them too); nothing is written unless every
replacement applies.  With KT320 unset the patched scripts' output is unchanged.   k320_patch_x86gen.py [dir]"""
import os, sys
D = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.abspath(__file__))

def patch(name, subs):
    p = os.path.join(D, name)
    t = open(p).read()
    if 'is_k320' in t or 'K320 = bool' in t:
        print(name, ': already patched'); return
    for old, new, n in subs:
        c = t.count(old)
        if c != n:
            raise SystemExit('%s: %r occurs %d times, expected %d' % (name, old[:90], c, n))
        t = t.replace(old, new)
    open(p, 'w').write(t)
    print(name, ': patched')

patch('x86_all.py', [
    ("def kdir(kernel):\n    return ('Win.' if is_win(kernel) else '') + DIRS[kbase(kernel)]\n",
     "# keccak320 twins (lib/linux_amd64 keccak320_<k>.o): kernel names `k320_<k>` (kttool entries with `k320 := true`),\n"
     "# programs in Kernels/K320/<Dir>; 80-byte nodes (10 words), 40-byte digests (5 words); segments generated with KT320=1.\n"
     "def is_k320(kernel):\n    return kbase(kernel).startswith('k320_')\n\n\n"
     "def k256(kernel):\n    \"\"\"the keccak256 System V kernel a kernel name derives from (directory name, lanes, per-kernel rules)\"\"\"\n"
     "    b = kbase(kernel)\n    return b[5:] if b.startswith('k320_') else b\n\n\n"
     "def kdir(kernel):\n    return ('Win.' if is_win(kernel) else '') + ('K320.' if is_k320(kernel) else '') + DIRS[k256(kernel)]\n", 1),
    ("    return LANES.get(kbase(kernel), 4)\n", "    return LANES.get(k256(kernel), 4)\n", 1),
    ("(kbase(BATCH_KERNEL).startswith('avx2_') or", "(k256(BATCH_KERNEL).startswith('avx2_') or", 1),
    ("        if WIN: e['KTWIN'] = '1'\n", "        if WIN: e['KTWIN'] = '1'\n        if is_k320(kernel): e['KT320'] = '1'\n", 1),
    ("    WIN = is_win(kernel)\n", "    WIN = is_win(kernel)\n    OW = 5 if is_k320(kernel) else 4   # digest words per node\n", 1),
    ("        lo, hi = (4 * min(nodes), 4 * (max(nodes) + 1)) if nodes else (0, 0)\n",
     "        lo, hi = (OW * min(nodes), OW * (max(nodes) + 1)) if nodes else (0, 0)\n", 1),
    ("decide (p.2 < {4 * N}))'}", "decide (p.2 < {OW * N}))'}", 2),
])

patch('x86_glue.py', [
    ("SYM = lambda k: f'keccaktree_keccak256_{k}'\n",
     "# KT320=1: a keccak320 twin (kernel `k320_<k>`, x86_all.is_k320): 80-byte nodes, 40-byte digests, the statement\n"
     "# layer and shared lemmas of Asm/K320 (mk_k320.py, mk_k320_x86.py).  Default: unchanged output.\n"
     "K320 = bool(os.environ.get('KT320'))\n"
     "NB, DB, IW, OW = (80, 40, 10, 5) if K320 else (64, 32, 8, 4)   # node / digest bytes, input / digest words\n"
     "SYM = lambda k: f'keccaktree_keccak{320 if K320 else 256}_{k}'\n", 1),
    ("        mm = re.match(r'^env \\(memVar rOutput \\(Int.ofNat \\(4 \\* (\\d+) \\+ (\\d+)\\)\\)\\) = ",
     "        mm = re.match(r'^env \\(memVar rOutput \\(Int.ofNat \\(' + str(OW) + r' \\* (\\d+) \\+ (\\d+)\\)\\)\\) = ", 1),
    ("for n in nodes for k in range(8, 25))\n", "for n in nodes for k in range(IW, 25))\n", 1),
    ("= input (q + 8 * (m : Int)) := by\n", "= input (q + {IW} * (m : Int)) := by\n", 1),
    ("{', '.join(['?_'] * (8 * len(nodes)))}", "{', '.join(['?_'] * (IW * len(nodes)))}", 1),
    ("absorbNode_lane6, absorbNode_lane7, nodeWords, rotl0]\n",
     "absorbNode_lane6, absorbNode_lane7, {'absorbNode_lane8, absorbNode_lane9, ' if K320 else ''}nodeWords, rotl0]\n", 1),
    ("        for ww in range(4):\n", "        for ww in range(OW):\n", 1),
    ('""" for ww in range(4)) + f"""      · omega\n', '""" for ww in range(OW)) + f"""      · omega\n', 1),
    ("(memVar rOutput (Int.ofNat (4 * n + w)))) =\n      T.mem rOutput (Int.ofNat (4 * (m + n) + w)) := by\n",
     "(memVar rOutput (Int.ofNat ({OW} * n + w)))) =\n      T.mem rOutput (Int.ofNat ({OW} * (m + n) + w)) := by\n", 1),
    ("    have hw : ∀ w : Nat, w < 4 → T.mem rOutput (Int.ofNat (4 * (m + {n}) + w)) =\n",
     "    have hw : ∀ w : Nat, w < {OW} → T.mem rOutput (Int.ofNat ({OW} * (m + {n}) + w)) =\n", 1),
    ("      rcases w with _ | _ | _ | _ | w\n", "      rcases w with {' | '.join(['_'] * OW)} | w\n", 1),
    ("    KNS, KMOD, LNS, ENT_T = ('X86KW', 'X86KernelWin', 'LibWin64', 'EntryWin') if WIN else ('X86K', 'X86Kernel', 'LibX86', 'EntryX86')\n",
     "    KNS, KMOD, LNS, ENT_T = ('X86KW', 'X86KernelWin', 'LibWin64', 'EntryWin') if WIN else ('X86K', 'X86Kernel', 'LibX86', 'EntryX86')\n"
     "    # keccak320 twin: the K320 copies of these modules; library shape and per-kernel forms of the keccak256 kernel\n"
     "    assert K320 == X.is_k320(kernel), 'KT320=1 goes with a k320_<k> kernel name'\n"
     "    kl = X.k256(kernel) if K320 else kernel\n"
     "    AQ = 'K320.' if K320 else ''\n"
     "    if K320: KNS, KMOD, LNS, kb = 'K320.' + KNS, 'K320.' + KMOD, 'K320.' + LNS, X.k256(kernel)\n", 1),
    ("        elif kernel in LEGACY and b0 == 0:\n", "        elif kl in LEGACY and b0 == 0:\n", 1),
    ("(hb : 64 * (off + c) ≤ 2 ^ 54)", "(hb : {NB} * (off + c) ≤ 2 ^ 54)", 5),
    ("  have hmb : 64 * m ≤ 2 ^ 54 := by omega\n", "  have hmb : {NB} * m ≤ 2 ^ 54 := by omega\n", 2),
    ("            bK = ptr_off(gdK[RI_]) // 64\n            assert ptr_off(gdK[RO_]) == 32 * bK\n",
     "            bK = ptr_off(gdK[RI_]) // NB\n            assert ptr_off(gdK[RO_]) == DB * bK\n", 1),
    ("(hb : 64 * (off + done + {N}) ≤ 2 ^ 54)", "(hb : {NB} * (off + done + {N}) ≤ 2 ^ 54)", 1),
    ("  have hmb : 64 * (off + done) ≤ 2 ^ 54 := by omega\n", "  have hmb : {NB} * (off + done) ≤ 2 ^ 54 := by omega\n", 1),
    ("(off_ + (64 if r == 1 else 32) * dn)", "(off_ + (NB if r == 1 else DB) * dn)", 1),
    ("  have hmb : 64 * off ≤ 2 ^ 54 := by omega\n", "  have hmb : {NB} * off ≤ 2 ^ 54 := by omega\n", 1),
    ("        imp = 'import Keccaktree.Asm.X86Ann'\n", "        imp = f'import Keccaktree.Asm.{AQ}X86Ann'\n", 1),
    ("        imp = 'import Keccaktree.Asm.LibX86'\n", "        imp = f'import Keccaktree.Asm.{AQ}LibX86'\n", 1),
    ("('' if kernel in LEGACY_LIB else 'set_option maxHeartbeats 4000000 in' + chr(10))}def kernel : Library.KernelThm X86.isa",
     "('' if kl in LEGACY_LIB else 'set_option maxHeartbeats 4000000 in' + chr(10))}def kernel : {AQ}Library.KernelThm X86.isa", 1),
    ("    text = '\\n'.join(L) + f'\\nend Keccaktree.Kernels.{d}.All\\n'\n",
     "    text = '\\n'.join(L) + f'\\nend Keccaktree.Kernels.{d}.All\\n'\n"
     "    if K320: text = text.replace('absorbNode', 'absorbNode320')   # the absorbed state of an 80-byte node (Asm/K320/Node.lean)\n", 1),
])
