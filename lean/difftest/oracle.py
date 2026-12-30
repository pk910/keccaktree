#!/usr/bin/env python3
"""Give the model the results of the hardware's `rdpid` / `cpuid` (x86).

    oracle.py <setdir>      states.txt + hw.txt + instrs.json  ->  states_model.txt

The model reads these results from its oracle (`mem rRodata`, cell `4 * instruction index`, for cpuid the
four cells from there: eax, ebx, ecx, edx).  For every state whose snippet executes such an instruction the
oracle cell is set to the value the hardware produced, with random upper 32 bits (the model must drop them):
the comparison then checks everything else the model claims — which registers are written, the zero
extension, that nothing else changes.  Only snippets that are a single oracle instruction are covered
(the destination must still hold the result at the end)."""
import json
import os
import random
import sys

d = sys.argv[1]
ins = json.load(open(os.path.join(d, 'instrs.json')))
entries = ins['entries']
rng = random.Random(1)
hw, cur = [], None
for ln in open(os.path.join(d, 'hw.txt')):
    w = ln.split()
    if not w:
        continue
    if w[0] == 'C':
        cur = {}
    elif w[0] == 'E':
        hw.append(cur)
    elif w[0] == 'G' and cur is not None:
        cur[int(w[1])] = int(w[2], 16)
out, n, k = [], -1, 0
for ln in open(os.path.join(d, 'states.txt')):
    w = ln.split()
    if w and w[0] == 'C':
        n += 1
        snip = int(w[1])
    if w and w[0] == 'E':
        p = entries[snip]
        x = ins['instrs'][p].split()
        h = hw[n]
        if x[0] == '.rdpid' and h:
            out.append('M 4 %d %x\n' % (4 * p, h[int(x[1])] | (rng.getrandbits(32) << 32)))
            k += 1
        elif x[0] == '.cpuid' and h:
            for j, r in enumerate((0, 3, 1, 2)):
                out.append('M 4 %d %x\n' % (4 * p + j, h[r] | (rng.getrandbits(32) << 32)))
            k += 1
    out.append(ln)
open(os.path.join(d, 'states_model.txt'), 'w').writelines(out)
print(d, 'oracle values for', k, 'states')
