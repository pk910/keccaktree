#!/usr/bin/env python3
"""results/manifest.txt for the tree on main (programs imported from lib/).

    python3 results/mkmanifest_head.py . > results/manifest.txt

Per kernel: the shipped object and the program (results/objects.txt, written by lean/import_lib.py manifest),
the proof files, and for every theorem either the axioms Lean printed in this tree
(results/attestation/head/out_*.txt: "checked here") or, when the program and the proof files are the ones of
the first proofs, the line of results/manifest_2ecd734.txt ("carried over": not re-elaborated in this tree).
"""
import hashlib, os, re, subprocess, sys
repo = sys.argv[1]
KN = 'Keccaktree.Kernels.'
def sha(p):
    return hashlib.sha256(open(os.path.join(repo, p), 'rb').read()).hexdigest()
def axioms(text):
    ax = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[(.*?)\]", text, re.S):
        names = [x.strip() for x in m.group(2).replace('\n', ' ').split(',') if x.strip()]
        std = [x for x in names if x in ('propext', 'Classical.choice', 'Quot.sound')]
        cert = [x for x in names if re.search(r'\._native\.bv_decide\.ax_[\d_]+$', x)]
        bad = [x for x in names if x not in std and x not in cert]
        ax[m.group(1)] = '%s + %d bv_decide certificates%s' % (', '.join(std), len(cert), ('; OTHER: ' + ', '.join(bad)) if bad else '')
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", text):
        ax[m.group(1)] = 'none'
    return ax
head = {}
hd = os.path.join(repo, 'results/attestation/head')
for f in sorted(os.listdir(hd)):
    if f.startswith('out_') and f.endswith('.txt'):
        t = open(os.path.join(hd, f)).read()
        if re.search(r'\berror\b', t) or 'sorryAx' in t:
            print('# WARNING: %s has errors' % f)
        head.update(axioms(t))
# the first proofs: section -> {file: sha}, {theorem: axioms line}
old = {}
sec = None
for l in open(os.path.join(repo, 'results/manifest_2ecd734.txt')):
    m = re.match(r'^\[(.+?)\]', l)
    if m:
        sec = old.setdefault(m.group(1), {'files': {}, 'th': {}, 'lib': None})
        m2 = re.match(r'^\[.+?\] (\S+) sha256 (\w+)', l)
        if m2:
            sec['files'][m2.group(1)] = m2.group(2)
        continue
    if sec is None:
        continue
    m = re.match(r'^\s+(?:program|file)\s+(\S+) sha256 (\w+)', l)
    if m:
        sec['files'][m.group(1)] = m.group(2)
    m = re.match(r'^\s+theorem\s+(\S+)', l)
    if m:
        last = m.group(1)
    m = re.match(r'^\s+axioms\s+(.*)$', l)
    if m:
        sec['th'][last] = m.group(1)
objs = {}
arch = []
cur = None
for l in open(os.path.join(repo, 'results/objects.txt')):
    if l.startswith('archive') or l.startswith('        buildinfo'):
        arch.append(l.rstrip())
    m = re.match(r'^(\w+)\s+(\S+\.o) sha256 (\w+)', l)
    if m:
        cur = m.group(1); objs[cur] = [m.group(2), m.group(3), '']
    m = re.match(r'^\s+program \S+ sha256 \w+: (.*)$', l)
    if m and cur:
        objs[cur][2] = m.group(1)
    m = re.match(r'^(\w+)\s+NOT MODELLED', l)
    if m:
        objs[m.group(1)] = None
X86 = [('x86_x1', 'X86X1'), ('avx2_x2', 'Avx2X2'), ('avx2_x4', 'Avx2X4'), ('avx2_x5', 'Avx2X5'), ('avx2_x6', 'Avx2X6'),
       ('avx2_x8', 'Avx2X8'), ('avx2_x9', 'Avx2X9'), ('avx2_x10', 'Avx2X10'), ('avx512vl_x4', 'Avx512vlX4'),
       ('avx512vl_x4d', 'Avx512vlX4d'), ('avx512_x8', 'Avx512X8'), ('avx512_x8d', 'Avx512X8d'), ('avx512_x9', 'Avx512X9'),
       ('avx512_x9d', 'Avx512X9d')]
ARM = [('scalar_x1', 'ScalarX1'), ('sha3_x2', 'Sha3X2'), ('neon_x2', 'NeonX2'), ('sha3_x3', 'Sha3X3'), ('sha3_x3r', 'Sha3X3r'),
       ('neon_x3', 'NeonX3'), ('sha3_x3u', 'Sha3X3u'), ('sha3_x3s', 'Sha3X3s')]
K = []
for k, ns in X86:
    th = (['X86X1.All.x86_x1_all', 'X86X1.Lib.norm_thm'] if ns == 'X86X1' else [ns + '.All.norm_thm']) + \
         [ns + '.Lib.kernel', ns + '.InPlaceAll.access_thm', ns + '.InPlaceAll.kernelAl']
    K.append((k, k, 'x86-64', ns, ns, th))
for k, ns in ARM:
    th = (['ScalarX1.All.scalar_x1_all'] if ns == 'ScalarX1' else [ns + '.All.all']) + \
         [ns + '.All.norm_thm', ns + '.All.kernel', ns + '.InPlaceAll.access_thm', ns + '.InPlaceAll.kernelAl']
    K.append((k, k, 'AArch64', ns, ns, th))
for k, ns in (('rv64_x1', 'Rv64X1'), ('zbb_x1', 'ZbbX1')):
    th = [ns + '.All.' + k + '_all', ns + '.All.kernel', ns + '.All.kernel_ch', ns + '.AllU.' + k + '_allU', ns + '.AllU.kernelU',
          ns + '.AllU.kernelU_ch', ns + '.InPlaceAll.access_thm', ns + '.InPlaceAll.kernelAl']
    K.append((k, k, 'RISC-V', ns, ns, th))
for k, pns in (('rvv', 'Rvv'), ('rvv_zvkb', 'RvvZvkb')):
    for V in (2, 4, 8):
        ns = '%sV%d' % (pns, V)
        th = [ns + '.All.' + t for t in ('all', 'all_ch', 'norm_thm', 'kernel', 'kernel_ch')] + \
             [ns + '.AllUM.norm_thmU', ns + '.AllUM.kernelU', ns + '.InPlaceAll.access_thm', ns + '.InPlaceAll.kernelAl']
        K.append(('%s_v%d' % (k, V), k, 'RISC-V VLEN %d' % (64 * V), ns, pns, th))
LIBS = [('AArch64 library', 'AArch64 library', 'ArmLib', ['ArmLib.lib_arm_all']),
        ('AArch64 library, in place', 'AArch64 library, in place', 'ArmLibInPlace', ['ArmLibInPlace.lib_inplace_arm_all']),
        ('x86-64 library', 'x86-64 library (every threshold configuration)', 'X86Lib', ['X86Lib.lib_x86_all']),
        ('x86-64 library, in place', 'x86-64 library, in place', 'X86LibInPlace', ['X86LibInPlace.lib_inplace_x86_all']),
        ('RISC-V library (VLEN 128/256/512, any vl choice)',) * 2 + ('RvLib',
         ['RvLib.lib2', 'RvLib.lib2ch', 'RvLib.lib4', 'RvLib.lib4ch', 'RvLib.lib8', 'RvLib.lib8ch']),
        ('RISC-V scalar library, any buffer alignment',) * 2 + ('RvLibU', ['RvLibU.libU', 'RvLibU.libU_ch']),
        ('RISC-V library, any buffer alignment',) * 2 + ('RvLibUV', ['RvLibUV.lib2U', 'RvLibUV.lib4U', 'RvLibUV.lib8U']),
        ('RISC-V library, in place',) * 2 + ('RvLibInPlace', ['RvLibInPlace.lib_inplace2', 'RvLibInPlace.lib_inplace4', 'RvLibInPlace.lib_inplace8'])]
gens = {}
for l in open(os.path.join(repo, 'results/gen_sha256.txt')):
    if l.strip():
        d, n, h = l.split()
        gens.setdefault(d.split('/')[0], []).append((d.split('/')[1], n, h))
w = print
git = lambda *a: subprocess.run(['git', '-C', repo] + list(a), capture_output=True, text=True, check=True).stdout.strip()
w('# keccaktree Lean verification: manifest of the kernels on main (programs imported from lib/)')
w('# regenerate: python3 lean/import_lib.py manifest > results/objects.txt; python3 results/mkmanifest_head.py . > results/manifest.txt')
w('# src/ tree %s' % git('rev-parse', 'HEAD:src'))
w('# axioms "checked here": #print axioms in this tree (results/attestation/head/), Lean 4.35.0')
w('# axioms "carried over": program and proof files byte-identical to the first proofs (results/manifest_2ecd734.txt,')
w('#   attestation results/attestation/final/); NOT re-elaborated in this tree')
w('# NOT CHECKED: neither')
for a in arch:
    w('# ' + a)
w('')
def th_lines(ths, osec, same):
    for t in ths:
        full = KN + t
        w('  theorem   ' + full)
        if full in head:
            w('    axioms  checked here: ' + head[full])
        elif same and osec and full in osec['th'] and 'NOT' not in osec['th'][full]:
            w('    axioms  carried over: ' + osec['th'][full])
        else:
            w('    axioms  NOT CHECKED')
for (name, kobj, isa, ns, pns, th) in K:
    w('[%s] %s' % (name, isa))
    o = objs.get(kobj)
    pp = 'lean/Keccaktree/Kernels/%s/Program.lean' % pns
    w('  object    %s sha256 %s' % (o[0], o[1]))
    w('  program   %s sha256 %s (%s)' % (pp, sha(pp), o[2]))
    osec = old.get(name)
    same = bool(osec)
    kd = 'lean/Keccaktree/Kernels/%s' % ns
    for f in [pp] + ['%s/%s' % (kd, f) for f in ('All.lean', 'AllU.lean', 'AllUIn.lean', 'AllUM.lean', 'Lib.lean', 'InPlaceAll.lean')]:
        if not os.path.exists(os.path.join(repo, f)):
            continue
        s = sha(f)
        eq = osec and osec['files'].get(f) == s
        same = same and bool(eq)
        if f != pp:
            w('  file      %s sha256 %s%s' % (f, s, '' if eq else ' (changed since the first proofs)' if osec and f in osec['files'] else ' (new)' if not osec or f not in osec['files'] else ''))
    w('  proof files and program %s' % ('identical to the first proofs' if same else 'differ from the first proofs: only "checked here" counts'))
    for (g, n, h) in sorted(gens.get(ns, [])):
        w('  gen       %s/%s %s %s' % (ns, g, n, h))
    th_lines(th, osec, same)
    w('')
w('[avx2_hybrid] x86-64: NOT MODELLED, NOT VERIFIED (rdpid, cpuid, a writable byte table; see lean/Keccaktree/Asm/LibShapes.lean)')
w('')
for (name, oname, mod, th) in LIBS:
    p = 'lean/Keccaktree/Kernels/%s.lean' % mod
    osec = old.get(oname)
    same = bool(osec) and osec['files'].get(p) == sha(p)
    w('[%s] %s sha256 %s%s' % (name, p, sha(p), '' if same else ' (changed since the first proofs)'))
    th_lines(th, osec, same)
    w('')
w('[core] lean/Keccaktree/Asm/LibShapes.lean, lean/Keccaktree/Dispatch.lean, lean/Keccaktree/Proof.lean, lean/Keccaktree/Proof320.lean')
for t in sorted(head):
    if not t.startswith(KN):
        w('  theorem   ' + t)
        w('    axioms  checked here: ' + head[t])
