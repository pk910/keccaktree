#!/usr/bin/env python3
"""Import the kernel programs from the shipped static libraries, and check that they correspond.

    import_lib.py import <kernel>... | all    rewrite Kernels/<Ns>/Program.lean from lib/<platform>/libkeccaktree.a
    import_lib.py check [<kernel>...]         fail unless every Program.lean corresponds to the shipped object
    import_lib.py manifest                    print the object manifest (results/objects.txt)
    import_lib.py check-darwin                lib/darwin_arm64 has the same kernel code as lib/linux_arm64 (needs
                                              llvm-objdump, LLVM_OBJDUMP=...; Mach-O is not imported itself)

The objects are taken from the archives CI commits (`ar x lib/<platform>/libkeccaktree.a`), never
from a local assembly of `src/`.  `asm2lean.py` translates each one; the result is compared with the
committed `Program.lean`:

    exact     the committed file is byte for byte what asm2lean.py produces from the shipped object
    padding   the instruction lists agree except for alignment padding (`.nop`) inside the final run
              of `.nop` / `.data` entries, i.e. after the last instruction of the code; rodata and
              the entry index agree.  The proof is about a program with a different number of
              padding nops than the shipped object has there.
    DIFFERENT anything else (the check fails)

In both accepted classes asm2lean.py has dropped the landing pad at the entry symbol (`endbr64`,
`bti c`) when the object has one; the manifest says so per kernel.
"""
import hashlib
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import asm2lean  # noqa: E402

X86 = ('linux_amd64', 'x86')
ARM = ('linux_arm64', 'arm')
RV = ('linux_riscv64', 'riscv')

# kernel -> (platform, isa, object stem, symbol, namespace directory)
KERNELS = {}


def _add(group, names):
    for name, ns in names:
        KERNELS[name] = (group[0], group[1], 'keccak256_' + name, 'keccaktree_keccak256_' + name, ns)


_add(X86, [('x86_x1', 'X86X1'), ('avx2_x2', 'Avx2X2'), ('avx2_x4', 'Avx2X4'), ('avx2_x5', 'Avx2X5'),
           ('avx2_x6', 'Avx2X6'), ('avx2_x8', 'Avx2X8'), ('avx2_x9', 'Avx2X9'), ('avx2_x10', 'Avx2X10'),
           ('avx2_hybrid', 'Avx2Hybrid'),
           ('avx512vl_x4', 'Avx512vlX4'), ('avx512vl_x4d', 'Avx512vlX4d'), ('avx512_x8', 'Avx512X8'),
           ('avx512_x8d', 'Avx512X8d'), ('avx512_x9', 'Avx512X9'), ('avx512_x9d', 'Avx512X9d')])
_add(ARM, [('scalar_x1', 'ScalarX1'), ('sha3_x2', 'Sha3X2'), ('neon_x2', 'NeonX2'), ('sha3_x3', 'Sha3X3'),
           ('sha3_x3r', 'Sha3X3r'), ('sha3_x3u', 'Sha3X3u'), ('sha3_x3s', 'Sha3X3s'), ('neon_x3', 'NeonX3')])
_add(RV, [('rv64_x1', 'Rv64X1'), ('zbb_x1', 'ZbbX1'), ('rvv', 'Rvv'), ('rvv_zvkb', 'RvvZvkb')])

# shipped kernels the instruction model cannot express
NOT_MODELLED = {'avx2_hybrid': 'rdpid, cpuid and a writable byte table (per-core dispatcher that tail-calls avx2_x8 / avx2_x6)'}

# keccak320 twins that the importer can translate today (the others need model additions: notes/head.md;
# the RVV twins translate since the strided segment forms are in Asm/Riscv.lean).
# Programs live in Kernels/K320/<Ns>/Program.lean, namespace Keccaktree.Kernels.K320.<Ns>.
# All eight AArch64 twins translate with the `st1 {v.d}[1]` / `stur` forms of the extended AArch64 model.
for _g, _k, _ns in ((X86, 'x86_x1', 'X86X1'), (ARM, 'scalar_x1', 'ScalarX1'), (RV, 'rv64_x1', 'Rv64X1'), (RV, 'zbb_x1', 'ZbbX1'),
                    (ARM, 'sha3_x2', 'Sha3X2'), (ARM, 'neon_x2', 'NeonX2'), (ARM, 'sha3_x3', 'Sha3X3'),
                    (ARM, 'sha3_x3r', 'Sha3X3r'), (ARM, 'sha3_x3u', 'Sha3X3u'), (ARM, 'sha3_x3s', 'Sha3X3s'),
                    (ARM, 'neon_x3', 'NeonX3'), (RV, 'rvv', 'Rvv'), (RV, 'rvv_zvkb', 'RvvZvkb')):
    KERNELS['k320_' + _k] = (_g[0], _g[1], 'keccak320_' + _k, 'keccaktree_keccak320_' + _k, 'K320/' + _ns)

# x86-64: the keccak320 twins of every kernel (Kernels/K320/<Ns>), and the Win64 objects of lib/windows_amd64
# (COFF; Kernels/Win/<Ns> and Kernels/Win/K320/<Ns>): all translate with the extended x86 model.
WIN = ('windows_amd64', 'x86')
_X86NS = [('x86_x1', 'X86X1'), ('avx2_x2', 'Avx2X2'), ('avx2_x4', 'Avx2X4'), ('avx2_x5', 'Avx2X5'), ('avx2_x6', 'Avx2X6'), ('avx2_x8', 'Avx2X8'), ('avx2_x9', 'Avx2X9'), ('avx2_x10', 'Avx2X10'), ('avx2_hybrid', 'Avx2Hybrid'), ('avx512vl_x4', 'Avx512vlX4'), ('avx512vl_x4d', 'Avx512vlX4d'), ('avx512_x8', 'Avx512X8'), ('avx512_x8d', 'Avx512X8d'), ('avx512_x9', 'Avx512X9'), ('avx512_x9d', 'Avx512X9d')]
for _k, _ns in _X86NS:
    KERNELS.setdefault('k320_' + _k, (X86[0], X86[1], 'keccak320_' + _k, 'keccaktree_keccak320_' + _k, 'K320/' + _ns))
    KERNELS['win_' + _k] = (WIN[0], WIN[1], 'keccak256_' + _k, 'keccaktree_keccak256_' + _k, 'Win/' + _ns)
    KERNELS['win_k320_' + _k] = (WIN[0], WIN[1], 'keccak320_' + _k, 'keccaktree_keccak320_' + _k, 'Win/K320/' + _ns)

CLASSES = {'x86': asm2lean.X86, 'arm': asm2lean.Arm, 'riscv': asm2lean.Riscv}


def sha256(path):
    with open(path, 'rb') as f:
        return hashlib.sha256(f.read()).hexdigest()


def program_path(ns):
    return os.path.join(HERE, 'Keccaktree', 'Kernels', *ns.split('/'), 'Program.lean')


class Archives:
    """The shipped archives, extracted once per platform into a private directory."""

    def __init__(self, libdir, tmp):
        self.libdir, self.tmp, self.done = libdir, tmp, {}

    def archive(self, platform):
        return os.path.join(self.libdir, platform, 'libkeccaktree.a')

    def obj(self, platform, stem):
        if platform not in self.done:
            d = os.path.join(self.tmp, platform)
            os.makedirs(d)
            subprocess.run(['ar', 'x', os.path.abspath(self.archive(platform))], cwd=d, check=True)
            self.done[platform] = d
        return os.path.join(self.done[platform], stem + '.o')


def translate(ar, kernel):
    """(Program.lean text, object path, elided landing pad or None) of a kernel's shipped object"""
    platform, isa, stem, sym, ns = KERNELS[kernel]
    obj = ar.obj(platform, stem)

    class Out:
        def __init__(self):
            self.parts = []

        def write(self, s):
            self.parts.append(s)

    out = Out()
    t = CLASSES[isa](obj, sym)
    t.emit('Keccaktree.Kernels.' + ns.replace('/', '.'), out)
    return ''.join(out.parts), obj, getattr(t, 'pad', None)


def split_program(text):
    """(instruction list, everything else) of a Program.lean"""
    m = re.search(r'def prog : Array Instr := #\[\n(.*?)\n\]\n', text, re.S)
    if not m:
        raise ValueError('no prog')
    ins = [re.sub(r',?\s*--\s*\d+\s*$', '', ln).strip() for ln in m.group(1).split('\n')]
    return ins, text[:m.start(1)] + text[m.end(1):]


def strip_padding(ins):
    """drop the `.nop`s of the final run of `.nop` / `.data` entries"""
    k = len(ins)
    while k > 0 and ins[k - 1] in ('.nop', '.data'):
        k -= 1
    return ins[:k] + [i for i in ins[k:] if i != '.nop']


def classify(new, old):
    if new == old:
        return 'exact'
    ni, nrest = split_program(new)
    oi, orest = split_program(old)
    if nrest == orest and strip_padding(ni) == strip_padding(oi):
        return 'padding'
    return 'DIFFERENT'


def rows(ar, kernels):
    for k in kernels:
        platform, isa, stem, sym, ns = KERNELS[k]
        path = program_path(ns)
        try:
            new, obj, pad = translate(ar, k)
        except Exception as e:  # the translator refuses what the model does not cover
            yield k, platform, stem, None, None, 'UNTRANSLATABLE (%s)' % e, None
            continue
        if not os.path.exists(path):
            cls = 'NO PROGRAM'
        else:
            with open(path) as f:
                cls = classify(new, f.read())
        yield k, platform, stem, sha256(obj), path, cls, pad


def text_words(obj, objdump):
    """(instruction words, {index: relocation target symbol}) of an AArch64 object's code section"""
    out = subprocess.run([objdump, '-d', '-r', '-z', obj], capture_output=True, text=True, check=True).stdout
    words, rel = [], {}
    for ln in out.splitlines():
        m = re.match(r'^\s*[0-9a-f]+:\s+((?:[0-9a-f]{2} ){4}|[0-9a-f]{8})\s', ln)
        if m:
            w = m.group(1).strip()
            if ' ' in w:   # byte order as stored (little endian) -> the word
                w = ''.join(reversed(w.split()))
            words.append(w)
            continue
        m = re.search(r'(?:R_AARCH64_\w+|ARM64_RELOC_\w+)\s+(\S+)', ln)
        if m and words:
            rel[len(words) - 1] = m.group(1).lstrip('_')
    return words, rel


def check_darwin(ar, objdump):
    """The Mach-O kernels of lib/darwin_arm64 against the ELF ones of lib/linux_arm64, which the programs are
    imported from: the same instruction words (code and constants) and the same relocation targets."""
    bad = 0
    for k, (platform, isa, stem, sym, ns) in KERNELS.items():
        if platform != 'linux_arm64':
            continue
        a = text_words(ar.obj('linux_arm64', stem), objdump)
        b = text_words(ar.obj('darwin_arm64', stem), objdump)
        same = a == b and len(a[0]) > 0
        bad += not same
        print('%-14s %s darwin_arm64/%s.o vs linux_arm64/%s.o (%d words, %d relocations)' % (
            k, 'same code' if same else 'DIFFERENT', stem, stem, len(a[0]), len(a[1])))
    return bad


def main(argv):
    libdir = os.environ.get('KT_LIB', os.path.join(ROOT, 'lib'))
    if len(argv) >= 2 and argv[1] == 'check-darwin':
        with tempfile.TemporaryDirectory(dir=os.environ.get('KT_TMP', HERE), prefix='.import-') as tmp:
            return 1 if check_darwin(Archives(libdir, tmp), os.environ.get('LLVM_OBJDUMP', 'llvm-objdump')) else 0
    if len(argv) < 2 or argv[1] not in ('import', 'check', 'manifest'):
        raise SystemExit(__doc__)
    names = argv[2:]
    if names == ['all'] or (not names and argv[1] != 'import'):
        names = list(KERNELS)
    for k in names:
        if k not in KERNELS:
            raise SystemExit('unknown kernel ' + k)
    with tempfile.TemporaryDirectory(dir=os.environ.get('KT_TMP', HERE), prefix='.import-') as tmp:
        ar = Archives(libdir, tmp)
        if argv[1] == 'import':
            for k in names:
                new, obj, pad = translate(ar, k)
                path = program_path(KERNELS[k][4])
                os.makedirs(os.path.dirname(path), exist_ok=True)
                old = open(path).read() if os.path.exists(path) else None
                if old != new:
                    with open(path, 'w') as f:
                        f.write(new)
                print('%-14s %s%s' % (k, 'unchanged' if old == new else 'WRITTEN',
                                      ' (entry landing pad `%s` dropped)' % pad if pad else ''))
            return 0
        bad = 0
        if argv[1] == 'manifest':
            print('# kernel objects of the shipped libraries (lib/<platform>/libkeccaktree.a, identified by their sha256;')
            print('# lib/ at a commit is the build of src/ at that commit: .github/scripts/build-libs.sh --check) and the Lean programs')
            print('# regenerate: python3 lean/import_lib.py manifest > results/objects.txt ; check: python3 lean/import_lib.py check')
            for p in sorted({KERNELS[k][0] for k in names}):
                with open(ar.archive(p) + '.sha256') as f:
                    committed = f.read().split()[0]
                actual = sha256(ar.archive(p))
                if committed != actual:
                    bad += 1
                with open(ar.archive(p) + '.buildinfo') as f:
                    info = ' | '.join(ln.strip() for ln in f if ln.strip())
                print('archive %s lib/%s/libkeccaktree.a sha256 %s%s\n        buildinfo: %s' % (
                    p, p, actual, '' if committed == actual else ' (MISMATCH with .sha256 %s)' % committed, info))
        for k, platform, stem, osha, path, cls, pad in rows(ar, names):
            if k in NOT_MODELLED and cls.startswith('UNTRANSLATABLE'):
                # shipped, but outside the machine model: there is no program and no proof (reported, not a failure)
                print('%-14s NOT MODELLED, NOT VERIFIED: %s/%s.o%s' % (k, platform, stem, ': ' + NOT_MODELLED[k] if argv[1] == 'manifest' else ''))
                continue
            ok = cls in ('exact', 'padding')
            bad += not ok
            if argv[1] == 'manifest':
                print('%-14s %s/%s.o sha256 %s\n%-14s program %s sha256 %s: %s%s' % (
                    k, platform, stem, osha, '', os.path.relpath(path, ROOT) if path else '-',
                    sha256(path) if path and os.path.exists(path) else '-', cls,
                    '; entry landing pad `%s` dropped' % pad if pad else ''))
            else:
                print('%-14s %-9s %s/%s.o%s' % (k, cls, platform, stem, ' (landing pad `%s` dropped)' % pad if pad else ''))
        if bad:
            print('%d kernel program(s) do not correspond to the shipped objects' % bad, file=sys.stderr)
        return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main(sys.argv))
