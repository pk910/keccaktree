#!/usr/bin/env python3
"""Generate RISC-V differential test cases (see x86gen.py / README.md).

    rvgen.py <kernel-objdump.txt> <outdir> <seed> <vlen> [states_per_instr] [per_template]

Snippets `c_<j>` end in `ret` (ra = the trampoline's kt_back; the model halts).  Branch templates
mark the taken path by `addi t6, t6, 1`.  ra, gp, tp are not part of the test (kernel instructions
writing ra are tested with t6 in its place)."""
import json
import os
import random
import re
import sys

W = 4096
MID = 16384
rng = random.Random()
REGS = ['zero', 'ra', 'sp', 'gp', 'tp', 't0', 't1', 't2', 's0', 's1', 'a0', 'a1', 'a2', 'a3', 'a4', 'a5', 'a6', 'a7',
        's2', 's3', 's4', 's5', 's6', 's7', 's8', 's9', 's10', 's11', 't3', 't4', 't5', 't6']
IDX = {r: i for i, r in enumerate(REGS)}
IDX['fp'] = 8
FREE = [r for r in REGS if r not in ('zero', 'ra', 'sp', 'gp', 'tp')]


def r64():
    return rng.getrandbits(64)


def R():
    return rng.choice(FREE)


class Roles:
    def __init__(self):
        self.ptr = set()
        self.count = set()
        self.shift = set()
        self.bptr = set()
        self.stride = set()
        self.seg = 0


def analyze(lines):
    roles = Roles()
    for text in lines:
        text = re.sub(r'^\d+:\s*', '', text.strip())
        if not text or text.startswith('.'):
            continue
        parts = text.split(None, 1)
        op = parts[0]
        args = [a.strip() for a in re.split(r',(?![^(]*\))', parts[1])] if len(parts) > 1 else []
        for a in args:
            m = re.match(r'^(-?\d+)?\((\w+)\)$', a)
            if m:
                roles.ptr.add(m.group(2))
        if op in ('beqz', 'bnez', 'beq', 'bne', 'bgeu'):
            for a in args[:-1]:
                roles.count.add(a)
        if op == 'vsetvli':
            roles.count.add(args[1])
        if op.endswith('.vx') and op.split('.')[0] in ('vsll', 'vsrl', 'vror'):
            roles.shift.add(args[2])
        if op in ('lbu', 'sb', 'vle8.v', 'vse8.v'):
            m = re.match(r'^(-?\d+)?\((\w+)\)$', args[1])
            if m and m.group(2) != 'sp':
                roles.bptr.add(m.group(2))     # byte addresses: any misalignment
        m = re.match(r'^v[ls]seg(\d)e64\.v$', op)
        if m:
            roles.seg = int(m.group(1))
        m = re.match(r'^v[ls]sseg(\d)e64\.v$', op)
        if m:
            roles.seg = int(m.group(1))
            roles.stride.add(args[2])          # the byte stride register
    # a pointer copied with `mv d, s` before its use as a base: s has d's role (the keccak320 bounce copies)
    for text in lines:
        m = re.match(r'^(?:\d+:\s*)?mv\s+(\w+),\s*(\w+)$', text.strip())
        if m:
            if m.group(1) in roles.ptr:
                roles.ptr.add(m.group(2))
            if m.group(1) in roles.bptr:
                roles.bptr.add(m.group(2))
    return roles


def gval(role):
    if role == 'count':
        k = rng.random()
        if k < 0.7:
            return ('d', rng.choice([0, 1, 2, 3, 4, 5, 7, 8, 9, 16, 17, rng.randrange(100)]))
        if k < 0.85:
            return ('d', rng.randrange(1 << 56))
        return ('p', rng.choice([1, 2, 3]), MID + 8 * rng.randrange(-32, 32))
    k = rng.random()
    if k < 0.8:
        return ('d', r64())
    if k < 0.9:
        return ('d', rng.choice([0, 1, (1 << 64) - 1, 1 << 63]))
    return ('d', rng.randrange(200))


def enc(v):
    if v[0] == 'd':
        return '%x' % (v[1] % (1 << 64)), False
    return '%x' % ((v[1] << 56) + v[2]), True


def make_state(roles, vlmax):
    g = {i: gval('data') for i in range(32)}
    g[0] = ('d', 0)
    g[1] = g[3] = g[4] = ('d', 0)
    g[2] = ('p', 3, MID + 16 * rng.randrange(-32, 32))
    for r in roles.count:
        if r in IDX and IDX[r] not in (0, 1, 3, 4):
            g[IDX[r]] = gval('count')
    pair = [r for r in roles.count if r in IDX]
    if len(pair) == 2 and rng.random() < 0.4:
        a, b = IDX[pair[0]], IDX[pair[1]]
        if rng.random() < 0.5:
            g[b] = g[a]
        elif g[a][0] == 'p':
            g[b] = ('p', g[a][1], g[a][2] + 8 * rng.choice([-1, 1]))
    for r in roles.shift:
        # the kernels' counts are constants < 64; any count (M9: the hardware uses its low 6 bits)
        g[IDX[r]] = ('d', rng.randrange(64) if rng.random() < 0.5 else r64())
    for r in roles.ptr:
        if r in IDX and IDX[r] not in (0, 1, 3, 4):
            base = MID + 8 * rng.randrange(-200, 200)
            if rng.random() < 0.03:
                base += 4
            g[IDX[r]] = ('p', 3 if r == 'sp' else rng.choice([1, 2, 3]), base)
    for r in roles.bptr:
        if r in IDX and IDX[r] not in (0, 1, 2, 3, 4):
            g[IDX[r]] = ('p', rng.choice([1, 2, 3]), MID + rng.randrange(-1600, 1600))
    for r in roles.stride:
        # the kernels' strides are 80 and 40; any multiple of 8 (the model's domain), sometimes anything
        # (not whole words, negative: the model refuses, the state is counted as `model err`)
        if r in IDX and IDX[r] not in (0, 1, 2, 3, 4):
            k = rng.random()
            g[IDX[r]] = ('d', 8 * rng.choice([roles.seg, roles.seg, 10, 5, rng.randrange(0, 24)]) if k < 0.85
                         else rng.randrange(0, 200) if k < 0.93 else (1 << 64) - 8 * rng.randrange(1, 12))
    out = []
    for i in range(32):
        h, p = enc(g[i])
        out.append('G %d %s%s' % (i, h, ' P' if p else ''))
    for i in range(32):
        out.append('V %d %s' % (i, ' '.join('%x' % (r64() if l < vlmax else 0) for l in range(8))))
    out.append('L %d' % rng.choice([vlmax, vlmax, rng.randrange(vlmax + 1)]))
    out.append('F 0 0 0 0')
    return out


CONTROL = {'j', 'bnez', 'beqz', 'bne', 'beq', 'bgeu', 'ret', 'nop', 'auipc'}
UNMODELLED = {'vle8.v', 'vse8.v'}       # tested by the byte-vector templates (they need an e8 vsetvli)


def kernel_instrs(dis):
    seen = set()
    for ln in open(dis):
        m = re.match(r'^\s+[0-9a-f]+:\t(.*)$', ln.rstrip('\n'))
        if not m:
            continue
        text = re.sub(r'\s*#.*$', '', m.group(1)).strip()
        op = text.split()[0]
        if op == '.insn':
            raise SystemExit('undecoded instruction in the kernel disassembly: ' + text)
        if op in CONTROL or op in UNMODELLED:
            continue
        if op == 'vsetvli' and 'e64,m1' not in text and 'e8,' not in text:
            continue
        text = re.sub(r'\bra\b', 't6', text)     # ra is the trampoline's return address
        seen.add(text)
    return sorted(seen)


def V(lo=0, hi=32):
    return 'v%d' % rng.randrange(lo, hi)


def mem(nf=1):
    b = rng.choice(FREE + ['sp'])
    return '%d(%s)' % (8 * rng.randrange(-60, 60), b)


VLMAX = 2
NTEMPL = 39


def t_k320(c):
    """the forms of the keccak320 twins: strided segment loads / stores (the stride in a register), an e8
    vsetvli asking for more than VLMAX, and the twins' bounce sequences (80-byte nodes, 40-byte digests)"""
    if c in (34, 35):
        nf = rng.randrange(2, 9)
        d = rng.randrange(0, 33 - nf)
        b = rng.choice(['a0', 'a1', 'a3', 's2', 'sp', 't1'])
        s = rng.choice(['a6', 't4', 's3', 'a5'])
        pre = []
        if rng.random() < 0.5:      # a constant stride, as in the kernels (`li a6, 80`)
            lo = nf if c == 35 and rng.random() < 0.8 else 0
            pre = ['li %s, %d' % (s, 8 * rng.choice([nf, 10, 5, rng.randrange(lo, 24)]))]
        if rng.random() < 0.3:      # with a vl set just before
            pre.append('vsetvli zero, %s, e64, m1, ta, ma' % rng.choice(['t0', 't3']))
        return pre + ['%s%de64.v v%d, (%s), %s' % ('vlsseg' if c == 34 else 'vssseg', nf, d, b, s)]
    if c == 36:
        # e8 vsetvli around and beyond VLMAX (= lmul * VLEN / 8 bytes)
        lmul = rng.choice([1, 2, 4, 8])
        vb = 8 * VLMAX * lmul
        n = rng.choice([vb, vb + 1, vb + 8, 2 * vb - 1, 2 * vb, 2 * vb + 1, rng.randrange(0, 3 * vb + 1), 8 * rng.randrange(0, 3 * vb // 8 + 1)])
        t = rng.choice(['t3', 't4', 'a5'])
        return ['li %s, %d' % (t, n), 'vsetvli %s, %s, e8, m%d, ta, ma' % (rng.choice(['zero', 'a5', 'a6', t]), t, lmul)]
    if c == 37:
        # the same, followed by a copy of the granted bytes (whole words)
        lmul = rng.choice([1, 2, 4, 8])
        vb = 8 * VLMAX * lmul
        n = 8 * rng.randrange(0, 3 * vb // 8 + 1)
        d = lmul * rng.randrange(32 // lmul)
        return ['li t3, %d' % n, 'vsetvli a5, t3, e8, m%d, ta, ma' % lmul, 'vle8.v v%d, (a3)' % d, 'vse8.v v%d, (a4)' % d,
                'add a3, a3, a5', 'add a4, a4, a5', 'sub t3, t3, a5']
    # the twins' bounce sequences (rvv / rvv_zvkb), with vl = k nodes
    k = rng.randrange(1, min(8, VLMAX) + 1)
    if c == 38:
        return ['li t0, %d' % k, 'vsetvli zero, t0, e64, m1, ta, ma', 'li a6, 80', 'mv a3, a1', 'slli t3, t0, 6',
                'slli t4, t0, 4', 'add t3, t3, t4', 'mv a4, sp',
                '3: vsetvli a5, t3, e8, m8, ta, ma', 'vle8.v v24, (a3)', 'vse8.v v24, (a4)', 'add a3, a3, a5',
                'add a4, a4, a5', 'sub t3, t3, a5', 'bnez t3, 3b', 'vsetvli zero, t0, e64, m1, ta, ma', 'mv a3, sp',
                'vlsseg8e64.v v0, (a3), a6', 'addi a3, a3, 64', 'vlsseg2e64.v v8, (a3), a6']
    return ['li t0, %d' % k, 'vsetvli zero, t0, e64, m1, ta, ma', 'li a6, 40', 'slli t3, t0, 5', 'slli t4, t0, 3',
            'add a5, t3, t4', 'vssseg5e64.v v0, (sp), a6', 'vsetvli zero, a5, e8, m8, ta, ma', 'vle8.v v24, (sp)',
            'vse8.v v24, (a0)']


def t_bytes(c):
    """byte loads/stores (any misalignment) and the e8 vector copies of the bounce paths"""
    if c == 27:
        return ['lbu %s, %d(%s)' % (R(), rng.randrange(-64, 64), R())]
    if c == 28:
        return ['sb %s, %d(%s)' % (R(), rng.randrange(-64, 64), R())]
    lmul = rng.choice([1, 2, 4, 8])
    words = rng.randrange(0, lmul * VLMAX + 1)
    d = lmul * rng.randrange(32 // lmul)
    t = rng.choice(['t3', 't4', 'a5'])
    b = rng.choice(['a0', 'a1', 'a3', 's2', 'sp'])
    if c in (29, 30):
        return ['li %s, %d' % (t, 8 * words), 'vsetvli zero, %s, e8, m%d, ta, ma' % (t, lmul),
                '%s v%d, (%s)' % ('vle8.v' if c == 29 else 'vse8.v', d, b)]
    if c == 31:
        # load a register group, store it elsewhere (another misalignment)
        b2 = rng.choice([x for x in ['a0', 'a1', 'a3', 's2', 'sp'] if x != b])
        return ['li %s, %d' % (t, 8 * words), 'vsetvli %s, %s, e8, m%d, ta, ma' % (rng.choice(['zero', 'a6']), t, lmul),
                'vle8.v v%d, (%s)' % (d, b), 'vse8.v v%d, (%s)' % (d, b2)]
    # the kernels' bounce sequences (rvv / rvv_zvkb), with vl = k nodes
    k = rng.randrange(1, min(8, VLMAX) + 1)
    if c == 32:
        return ['li t0, %d' % k, 'slli t3, t0, 6', 'vsetvli zero, t3, e8, m8, ta, ma', 'vle8.v v24, (a1)',
                'vse8.v v24, (sp)', 'vsetvli zero, t0, e64, m1, ta, ma', 'vlseg8e64.v v0, (sp)']
    return ['li t0, %d' % k, 'vsetvli zero, t0, e64, m1, ta, ma', 'vsseg4e64.v v0, (sp)', 'slli t3, t0, 5',
            'vsetvli zero, t3, e8, m4, ta, ma', 'vle8.v v24, (sp)', 'vse8.v v24, (a0)']


def t_rv():
    c = rng.randrange(NTEMPL + 1)
    if c >= 34:
        return t_k320(c)
    if c >= 27:
        return t_bytes(c)
    if c == 0:
        return ['%s %s, %s, %s' % (rng.choice(['xor', 'or', 'and', 'add', 'sub', 'andn']), R(), R(), R())]
    if c == 1:
        op = rng.choice(['xori', 'ori', 'andi', 'addi'])
        return ['%s %s, %s, %d' % (op, R(), R(), rng.randrange(-2048, 2048))]
    if c == 2:
        return ['%s %s, %s, %d' % (rng.choice(['slli', 'srli', 'rori']), R(), R(), rng.randrange(64))]
    if c == 3:
        return ['li %s, %d' % (R(), rng.randrange(-2048, 2048))]
    if c == 4:
        return ['mv %s, %s' % (R(), rng.choice(FREE + ['sp']))]
    if c == 5:
        return ['not %s, %s' % (R(), R())]
    if c == 6:
        r = R()
        if rng.random() < 0.5:
            return ['1: auipc %s, %%pcrel_hi(.LRC+%d)' % (r, 8 * rng.randrange(32)), 'addi %s, %s, %%pcrel_lo(1b)' % (r, r)]
        return ['1: auipc %s, %%pcrel_hi(.LRC+%d)' % (r, 8 * rng.randrange(32)), 'ld %s, %%pcrel_lo(1b)(%s)' % (r, r)]
    if c == 7:
        return ['ld %s, %s' % (R(), mem())]
    if c == 8:
        return ['sd %s, %s' % (R(), mem())]
    if c == 9:
        cnd = rng.choice(['beqz %s, 1f' % R(), 'bnez %s, 1f' % R(), 'beq %s, %s, 1f' % (R(), R()),
                          'bne %s, %s, 1f' % (R(), R()), 'bgeu %s, %s, 1f' % (R(), R())])
        return [cnd, 'ret', '1: addi t6, t6, 1']
    if c == 10:
        return ['j 1f', 'ret', '1: addi t6, t6, 1']
    if c == 11:
        return ['vsetvli %s, %s, e64, m1, %s, %s' % (R(), R(), rng.choice(['ta', 'tu']), rng.choice(['ma', 'mu']))]
    if c == 12:
        return ['%s %s, %s, %s' % (rng.choice(['vxor.vv', 'vand.vv', 'vor.vv', 'vandn.vv']), V(), V(), V())]
    if c == 13:
        return ['vnot.v %s, %s' % (V(), V())]
    if c == 14:
        return ['%s %s, %s, %d' % (rng.choice(['vsll.vi', 'vsrl.vi']), V(), V(), rng.randrange(32))]
    if c == 15:
        return ['vror.vi %s, %s, %d' % (V(), V(), rng.randrange(64))]
    if c == 16:
        return ['%s %s, %s, %s' % (rng.choice(['vsll.vx', 'vsrl.vx', 'vror.vx']), V(), V(), R())]
    if c == 17:
        return ['vxor.vx %s, %s, %s' % (V(), V(), R())]
    if c == 18:
        return ['vmv.v.i %s, %d' % (V(), rng.randrange(-16, 16))]
    if c == 19:
        return ['vmv.v.x %s, %s' % (V(), R())]
    if c == 20:
        return ['vmv.v.v %s, %s' % (V(), V())]
    if c in (21, 22):
        nf = rng.randrange(2, 9)
        d = rng.randrange(0, 33 - nf)
        b = rng.choice(FREE + ['sp'])
        return ['%s%de64.v v%d, (%s)' % ('vlseg' if c == 21 else 'vsseg', nf, d, b)]
    if c == 23:
        return ['vsetvli zero, %s, e64, m1, ta, ma' % R(), 'vxor.vv %s, %s, %s' % (V(), V(), V())]
    if c == 24:
        return ['xor %s, %s, %s' % (R(), R(), R())]
    if c == 25:
        return ['andn %s, %s, %s' % (R(), R(), R())]
    return ['rori %s, %s, %d' % (R(), R(), rng.randrange(64))]


def main():
    dis, outdir, seed, vlen = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    nstate = int(sys.argv[5]) if len(sys.argv) > 5 else 2
    ntempl = int(sys.argv[6]) if len(sys.argv) > 6 else 40
    vlmax = vlen // 64
    global VLMAX
    VLMAX = vlmax
    rng.seed(seed * 1000 + vlen)
    snips, states = [], []

    def add(lines, src, n):
        j = len(snips)
        snips.append(lines)
        roles = analyze(lines)
        for _ in range(n):
            states.append((j, rng.getrandbits(63), make_state(roles, vlmax), src, ' ; '.join(lines)))

    for t in kernel_instrs(dis):
        if t.startswith('ld ') and re.search(r'\(t\d\)$', t) and False:
            continue
        add([t], 'kernel', nstate)
    for _ in range(ntempl * (NTEMPL + 1)):
        add(t_rv(), 'tmpl-rv', 2)
    d = os.path.join(outdir, 'rv%d' % vlen)
    os.makedirs(d, exist_ok=True)
    with open(os.path.join(d, 'cases.S'), 'w') as f:
        f.write('.option norvc\n.option norelax\n.attribute arch, "rv64gcv_zbb_zvkb"\n.text\n.globl kt_text0\nkt_text0:\n')
        for j, lines in enumerate(snips):
            f.write('.globl c_%d\n.type c_%d, @function\nc_%d:\n' % (j, j, j))
            for ln in lines:
                f.write('\t%s\n' % ln)
            if lines[-1].strip() != 'ret':
                f.write('\tret\n')
        f.write('.section .rodata\n.balign 64\n.LRC:\n')
        for _ in range(64):
            f.write('\t.quad 0x%x\n' % r64())
        f.write('.section .data.rel.ro\n.globl kt_ro_addr\n.balign 8\nkt_ro_addr:\n\t.quad .LRC\n')
        f.write('.section .note.GNU-stack,"",@progbits\n')
    with open(os.path.join(d, 'table.S'), 'w') as f:
        f.write('.section .data.rel.ro\n.globl kt_cases\n.balign 8\nkt_cases:\n')
        for j in range(len(snips)):
            f.write('\t.quad c_%d\n' % j)
        f.write('.section .note.GNU-stack,"",@progbits\n')
    meta = []
    with open(os.path.join(d, 'states.txt'), 'w') as f:
        for j, sd, lines, src, text in states:
            f.write('C %d %x\n' % (j, sd))
            for ln in lines:
                f.write(ln + '\n')
            f.write('E\n')
            meta.append({'snip': j, 'src': src, 'text': text})
    json.dump(meta, open(os.path.join(d, 'meta.json'), 'w'))
    print('rv%d' % vlen, len(snips), 'snippets', len(states), 'states')


if __name__ == '__main__':
    main()
