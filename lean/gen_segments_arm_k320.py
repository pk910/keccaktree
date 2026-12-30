#!/usr/bin/env python3
"""Generate the segment proofs of the AArch64 all-count theorems (Keccaktree/Kernels/<Ns>/All.lean).

    gen_segments_arm.py <kernel> [build P]

keccak320 twins (`k320_<kernel>`: the kttool entry of the twin, program `Kernels/K320/<Ns>`): the same frame
with shifted indices, ten input and five digest words per node; `gen_plan_proof.py` runs with `KT320=1`.
Environment (testing): `KT_OUTROOT` (default `Keccaktree/Kernels`) and `KT_PLANS` (default `plans`) redirect
the generated directories and the plan/log files.

A kernel's run is cut into segments (`GenS*` modules, `gen_plan_proof.py` in segment mode), each proved once
at every relocated position; the count-dependent instructions between them (`cbz`/`cmp`/`subs`/`sub` of the
count, `csel` on its flags, `b.cond`, `ret`, the tail call) are the concrete lemmas of `Asm/ArmSteps.lean`.
Segments marked `flags` neither read nor write the flags (`seg_flags`: they run from any flags).

Each segment: (gen dir, plan count, entry, end, body?, end-control spec, write-ok, moves, data?, flags?)
  plan count : the recorded run the segment is taken from (`find_plan.py <kernel> <count> <lanes>`)
  body       : the segment hashes (cuts from the plan inside [entry, end), every node advancing)
  end ctl    : list of literal ids and names of other segments ('@GenSX' = that segment's start control words)
"""
import ast, json, os, re, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
OUTW = lambda n, w=4: f'fun p => (p.1 == 3) || (p.1 == 2 && decide (0 ≤ p.2) && decide (p.2 < {w * n}))'
STACK = 'fun p => p.1 == 3'
NONE = 'fun _ => false'

# kernel: (Ns, lanes, forbid, [segments in generation order])
KERNELS = {
    'scalar_x1': ('ScalarX1', 0, '258,2097411', [
        ('GenSX', 1, 2444, 2450, False, [], NONE, '', False, True),
        ('GenSB', 1, 7, 2442, True, ['@GenSX', 256, 257, 287], OUTW(1), '258:258', True, True),
        ('GenSE1', 1, 0, 6, False, ['@GenSB', '@GenSX'], STACK, '258:258', False, True),
    ]),
}
# the keccak320 twins of the two-node kernels: the same frame (the body loads 10 lanes and stores 5 words per node)
for k, ns, cbz, subs, ret in (('sha3_x2', 'Sha3X2', 4, 1597, 1603), ('neon_x2', 'NeonX2', 4, 3786, 3792),
                              ('k320_sha3_x2', 'K320.Sha3X2', 4, 1623, 1629), ('k320_neon_x2', 'K320.NeonX2', 4, 3840, 3846)):
    W = 5 if k.startswith('k320_') else 4
    KERNELS[k] = (ns, 2, '258', [
        ('GenSX', 2, subs + 2, ret, False, [], NONE, '', False, True),
        ('GenSBo', 1, 11, subs, True, ['@GenSX'], OUTW(1, W), '258:258', True, True),
        ('GenSBe', 2, 11, subs, True, ['@GenSX', 256, 257, 287], OUTW(2, W), '258:258', True, True),
        ('GenSHa', 3, 9, 11, False, ['@GenSBe'], NONE, '258:258', False, False),
        ('GenSHb', 2, 9, 11, False, ['@GenSBe'], NONE, '258:258', False, False),
        ('GenSHc', 1, 9, 11, False, ['@GenSBo'], NONE, '258:258', False, False),
        ('GenSH', 2, 5, 8, False, ['@GenSHa', '@GenSHb', '@GenSHc'], NONE, '258:258', False, True),
        ('GenSE1', 2, 0, 4, False, ['@GenSH', '@GenSX'], STACK, '258:258', False, True),
    ])

for k, ns, cell, sub, ret in (('sha3_x3', 'Sha3X3', 2097411, 4538, 4553), ('neon_x3', 'NeonX3', 2097379, 6222, 6237),
                              ('sha3_x3s', 'Sha3X3s', 2097411, 4654, 4669)):
    KERNELS[k] = (ns, 2, f'258,{cell}', [
        ('GenSX', 3, sub + 3, ret - 2, False, [256, 257, 287], NONE, '258:258', False, True),
        ('GenSB', 3, 12, sub, True, ['@GenSX', 256, 257, 287], OUTW(3), '258:258', True, True),
        ('GenSE1', 3, 2, 12, False, ['@GenSB'], STACK, '258:258', False, True),
    ])

# their keccak320 twins (K320_PREP.md): the same frames with the twin's indices, five digest words per node
for k, ns, cell, sub, ret in (('k320_sha3_x3', 'K320.Sha3X3', 2097411, 4603, 4618), ('k320_neon_x3', 'K320.NeonX3', 2097379, 6311, 6326),
                              ('k320_sha3_x3s', 'K320.Sha3X3s', 2097411, 4719, 4734)):
    KERNELS[k] = (ns, 2, f'258,{cell}', [
        ('GenSX', 3, sub + 3, ret - 2, False, [256, 257, 287], NONE, '258:258', False, True),
        ('GenSB', 3, 12, sub, True, ['@GenSX', 256, 257, 287], OUTW(3, 5), '258:258', True, True),
        ('GenSE1', 3, 2, 12, False, ['@GenSB'], STACK, '258:258', False, True),
    ])

KERNELS['sha3_x3r'] = ('Sha3X3r', 2, '258,2097411', [
    ('GenSX', 3, 4634, 4644, False, [256, 257, 287], NONE, '258:258', False, True),
    ('GenSB', 3, 14, 4629, True, ['@GenSX', 256, 257, 287], OUTW(3), '258:258', True, True),
    ('GenSE1', 3, 4, 14, False, ['@GenSB'], STACK, '258:258', False, True),
])


# sha3_x3u: as sha3_x3, with the pair tail (`cmp x2, #2; b.ne; b sha3_x2; b scalar_x1`) between `cbz` and `ret`
KERNELS['sha3_x3u'] = ('Sha3X3u', 2, '258,2097411', [
    ('GenSX', 3, 4078, 4088, False, [256, 257, 287], NONE, '258:258', False, True),
    ('GenSB', 3, 12, 4075, True, ['@GenSX', 256, 257, 287], OUTW(3), '258:258', True, True),
    ('GenSE1', 3, 2, 12, False, ['@GenSB'], STACK, '258:258', False, True),
])


KERNELS['k320_sha3_x3r'] = ('K320.Sha3X3r', 2, '258,2097411', [
    ('GenSX', 3, 4710, 4720, False, [256, 257, 287], NONE, '258:258', False, True),
    ('GenSB', 3, 14, 4705, True, ['@GenSX', 256, 257, 287], OUTW(3, 5), '258:258', True, True),
    ('GenSE1', 3, 4, 14, False, ['@GenSB'], STACK, '258:258', False, True),
])
KERNELS['k320_sha3_x3u'] = ('K320.Sha3X3u', 2, '258,2097411', [
    ('GenSX', 3, 4142, 4152, False, [256, 257, 287], NONE, '258:258', False, True),
    ('GenSB', 3, 12, 4139, True, ['@GenSX', 256, 257, 287], OUTW(3, 5), '258:258', True, True),
    ('GenSE1', 3, 2, 12, False, ['@GenSB'], STACK, '258:258', False, True),
])


# the common round cuts of the three-node kernels (gen_all.sh: round r of every node complete at step t_r)
COMMON_CUTS = {
    'sha3_x3': [210, 403, 596, 789, 982, 1175, 1368, 1561, 1754, 1947, 2140, 2333, 2526, 2719, 2912, 3105, 3298, 3491,
                3684, 3877, 4070, 4263, 4456],
    'neon_x3': [254, 520, 786, 1052, 1318, 1584, 1850, 2116, 2382, 2648, 2914, 3180, 3446, 3712, 3978, 4244, 4510, 4776,
                5042, 5308, 5574, 5840, 6106],
    'sha3_x3r': [213 + 197 * r for r in range(23)],
    'sha3_x3s': [215 + 198 * r for r in range(23)],
    'sha3_x3u': [190 + 173 * r for r in range(23)],
    # keccak320 twins (find_cuts.py <k> 3 2, K320_PREP.md)
    'k320_sha3_x3': [264 + 193 * r for r in range(23)],
    'k320_sha3_x3r': [266 + 197 * r for r in range(23)],
    'k320_sha3_x3u': [244 + 173 * r for r in range(23)],
    'k320_sha3_x3s': [269 + 198 * r for r in range(23)],
    'k320_neon_x3': [332 + 266 * r for r in range(23)],
}


def digest_kinds(kernel, count, lanes, steps):
    """node -> the round-24 kinds 0..3 (digest words; keccak320: 0..4) present after `steps` steps"""
    kt = os.path.join(HERE, '.lake/build/bin/kttool')
    out = subprocess.run([kt, 'matches', kernel, str(count), str(steps), str(lanes)], capture_output=True, text=True, check=True).stdout
    have = {}
    for ln in out.splitlines():
        m = re.match(r'^\((?:\.reg|\.mem|\.gd).*?\) (\d+) (\d+) (\d+) (\d+)$', ln)
        if m:
            node, rnd, kind = int(m.group(1)), int(m.group(2)), int(m.group(3))
            if rnd == 24 and kind < (5 if kernel.startswith('k320_') else 4):
                have.setdefault(node, set()).add(kind)
    return have


def settle_digest_cuts(kernel, count, lanes, cuts, rounds, end):
    """a node's round-24 cut must hold its four digest words (find_plan counts any four round-24 lanes; the
    iota of lane 0 may come later): delay such a cut until the digest words are all there (keccak320: five)"""
    want = set(range(5 if kernel.startswith('k320_') else 4))
    out_c, out_r = [], [rounds[0]]
    for i, t in enumerate(cuts):
        r_prev, r_new = out_r[-1], rounds[i + 1]
        fin = [n for n in range(count) if r_new[n] == 24 and r_prev[n] != 24]
        if fin:
            while t + 1 < end - 1 and not all(digest_kinds(kernel, count, lanes, t + 1).get(n, set()) >= want for n in fin):
                t += 1
            print(f'  digest cut for nodes {fin}: {cuts[i]} -> {t}', flush=True)
        if out_c and t <= out_c[-1]:
            out_r[-1] = r_new        # merged into the previous cut
            continue
        out_c.append(t); out_r.append(r_new)
    out_r.append(rounds[-1])
    return out_c, out_r


def ctl0_of(log):
    l = [l for l in open(log).read().splitlines() if l.startswith('control words')][0]
    return ast.literal_eval(l.split(':', 1)[1].strip())[0]


def main():
    kernel = sys.argv[1]
    ns, lanes, forbid, segs = KERNELS[kernel]
    os.chdir(HERE)
    k320 = kernel.startswith('k320_')
    root = os.environ.get('KT_OUTROOT', 'Keccaktree/Kernels')
    pdir = os.environ.get('KT_PLANS', 'plans')
    os.makedirs(pdir, exist_ok=True)
    plans = {}
    ctl0 = {}
    for (g, count, a, b, body, endc, wok, moves, data, flags) in segs:
        if count not in plans:
            out = subprocess.run(['python3', 'find_plan.py', kernel, str(count), str(lanes)], capture_output=True, text=True, check=True).stdout
            plans[count] = json.loads(out)
        p = plans[count]
        if body and kernel in COMMON_CUTS:
            # interleaved nodes (a NEON pair and a scalar node): cut where every node has finished round r
            # (the single-batch cuts); the per-node completions leave partial parities unlabelled
            cuts = [t for t in COMMON_CUTS[kernel] if a < t + 1 < b]
            rounds = [[0] * count] + [[i + 1] * count for i in range(len(cuts))] + [[24] * count]
        elif body:
            sel = [i for i, t in enumerate(p['cuts']) if a < t + 1 < b]
            cuts = [p['cuts'][i] for i in sel]
            rounds = [[0] * count] + [p['rounds'][i + 1] for i in sel] + [[24] * count]
            cuts, rounds = settle_digest_cuts(kernel, count, lanes, cuts, rounds, b)
        else:
            cuts, rounds = [], [[0] * count, [0] * count]
        pf = f'{pdir}/{kernel}_{g}.json'
        json.dump({'kernel': kernel, 'count': count, 'lanes': lanes, 'entry': a, 'end': b, 'cuts': cuts, 'rounds': rounds}, open(pf, 'w'))
        end = set()
        for x in endc:
            end |= set(ctl0[x[1:]]) if isinstance(x, str) else {x}
        env = dict(os.environ, PLAN=pf, OUTDIR=f'{root}/{ns.replace(".", "/")}/{g}', GEN=g, NS=f'{ns}.{g}', PROG_NS=ns, ISA='Arm',
                   BATCH='1', SEG='1', END_CTL=','.join(map(str, sorted(end))), FORBID_CTL=forbid, WRITE_OK=wok, MOVES=moves,
                   MOVE_CHAIN='1', DATA='' if data else '0', LOOP='')
        if flags:
            env['FLAG_OBL'] = 'Arm.flagObl'
        if k320:
            env['KT320'] = '1'
        subprocess.run(['rm', '-rf', env['OUTDIR']], check=True)
        log = f'{pdir}/gen_{kernel}_{g}.log'
        with open(log, 'w') as f:
            subprocess.run(['python3', 'gen_plan_proof.py', kernel, ns, str(count), str(lanes)], env=env, stdout=f, stderr=subprocess.STDOUT, check=True)
        ctl0[g] = ctl0_of(log)
        print(f'{g}: [{a},{b}) count {count} ctl0 {ctl0[g]} end {sorted(end)}', flush=True)
    # every hand-over target's start control words must be among the end control words the segment before provides
    if len(sys.argv) > 2 and sys.argv[2] == 'build':
        P = sys.argv[3] if len(sys.argv) > 3 else '4'
        for (g, *_r) in reversed(segs):
            k = len([f for f in os.listdir(f'{root}/{ns.replace(".", "/")}/{g}') if f.startswith('Slice')])
            subprocess.run(['./build_plan.sh', ns, g, str(k), P])
            r = subprocess.run(['lake', 'build', f'Keccaktree.Kernels.{ns}.{g}.Seg'], capture_output=True, text=True)
            print('\n'.join(l for l in r.stdout.splitlines() if 'error' in l or f'Built Keccaktree.Kernels.{ns}.{g}.Seg' in l), flush=True)


if __name__ == '__main__':
    main()
