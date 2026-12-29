#!/usr/bin/env python3
"""Emit `Keccaktree/Kernels/<Dir>/All.lean`: the every-count theorem of an x86 kernel (`NormThm`) from its
generated segments (`x86_all.py gen`) and the count steps of its frame (`Asm/X86Frame.lean`).

    x86_glue.py <kernel>

Structure of the proof (names as emitted):
  * `exit_<X>`  : from a state at the start cut of exit segment X (relocated to node `m`) — the run is done;
  * `body_<z>`  : one iteration of the loop body from the loop head (flag variant z) to the loop control;
  * `afterB`    : from the loop control after k+1 iterations, by induction on the remaining nodes;
  * `afterP`    : from the loop guard after the prologue (all counts: literal cases below `M`, then `M ≤ c`);
  * `norm_thm`  : from the entry (count steps of the entry policy, prologue).
"""
import json, os, re, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import x86_all as X

HERE = os.path.dirname(os.path.abspath(__file__))
BIG = 10 ** 6
THRESH = bool(os.environ.get('THRESH'))
# kernels proved with an earlier emitter: their committed glue is reproduced as it was
LEGACY = {'avx2_x2'}
LEGACY_LIB = {'avx2_x2', 'avx2_x4'}
OUT = os.environ.get('GLUE_OUT')   # write All/Lib there instead of the kernel's directory (reproduction checks)
UNREACH = bool(os.environ.get('UNREACH'))   # set on retry: loop-head counts no run reaches
# KT320=1: a keccak320 twin (kernel `k320_<k>`, x86_all.is_k320): 80-byte nodes, 40-byte digests, the statement
# layer and shared lemmas of Asm/K320 (mk_k320.py, mk_k320_x86.py).  Default: unchanged output.
K320 = bool(os.environ.get('KT320'))
NB, DB, IW, OW = (80, 40, 10, 5) if K320 else (64, 32, 8, 4)   # node / digest bytes, input / digest words
SYM = lambda k: f'keccaktree_keccak{320 if K320 else 256}_{k}'


class Val:
    """a register value along count steps: Lean expression + Python value (None: symbolic) + a representative
    value deciding the branches of a symbolic path"""
    def __init__(self, lean, py, rep=None):
        self.lean, self.py = lean, py
        self.rep = py if rep is None else rep


def fixed_of(ch):
    """the count registers with literal values (closed: decidable hand-over checks)"""
    items = [f'({r}, {lit(v.py)})' for r, v in sorted(ch.vals.items()) if v.py is not None]
    return '[' + ', '.join(items) + ']'


def lit(v):
    return f'({v} : Int)' if v >= 0 else f'(({v}) : Int)'


class FrChain:
    """emit a chain of count steps: `have f<i> := ...`"""
    def __init__(self, prog, rodata, name, out, indent):
        self.prog, self.rodata, self.f, self.out, self.ind = prog, rodata, name, out, indent
        self.i = 0
        self.vals = {}     # reg -> Val
        self.zf = self.cf = None
        self.flags_known = False
        self.pc = None
        self.steps = 0

    def cur(self):
        if getattr(self, 'f0', None) and self.i == 0:
            return self.f0
        return f'{self.f}{self.i}'

    def emit(self, s):
        self.out.append(' ' * self.ind + s)

    def nxt(self, expr):
        self.i += 1
        self.emit(f'have {self.cur()} := {expr}')
        self.steps += 1

    def mem(self):
        return '(by simp [setVal])'

    def bound(self):
        return 'fr_lo', 'fr_hi'

    def step(self):
        """one count step at self.pc; returns ('ok'|'tail', info)"""
        pc = self.pc
        op, a = X.parse(self.prog[pc])
        hi = f'(by decide +kernel : prog.getD {pc} .nop = {self.prog[pc]})'
        p = self.cur()
        V = self.vals
        if op == 'cmpi':
            v = V[a[0]]
            self.nxt(f'{p}.cmpi {a[0]} ({a[1]}) {v.lean} {hi} {self.mem()} (by fr_lo) (by fr_hi)')
            self.zf_lean = f'{v.lean} = {a[1]}'
            self.zf, self.cf = v.rep == a[1], v.rep < a[1]
            self.flags_known = v.py is not None
            self.pc = pc + 1
        elif op == 'test':
            v = V[a[0]]
            self.nxt(f'{p}.test {a[0]} {v.lean} {hi} {self.mem()} (by fr_lo) (by fr_hi)')
            self.zf, self.cf = v.rep == 0, False
            self.flags_known = v.py is not None
            self.pc = pc + 1
        elif op == 'sub':
            v = V[a[0]]
            self.nxt(f'{p}.sub {a[0]} (by decide) ({a[1]}) {v.lean} {hi} {self.mem()} (by fr_lo) (by fr_hi)')
            self.zf_lean = f'{v.lean} = {a[1]}'
            self.zf, self.cf = v.rep == a[1], v.rep < a[1]
            self.flags_known = v.py is not None
            V[a[0]] = Val(f'({v.lean} - {a[1]})', None if v.py is None else v.py - a[1], v.rep - a[1])
            self.pc = pc + 1
        elif op == 'movi':
            self.nxt(f'{p}.movi {a[0]} (by decide) ({a[1]}) {hi}')
            V[a[0]] = Val(lit(a[1]), a[1])
            self.pc = pc + 1
        elif op == 'mov':
            v = V[a[1]]
            self.nxt(f'{p}.mov {a[0]} {a[1]} (by decide) {v.lean} {hi} {self.mem()}')
            V[a[0]] = v
            self.pc = pc + 1
        elif op == 'xorz':
            self.nxt(f'{p}.xorz {a[0]} (by decide) {hi}')
            V[a[0]] = Val('(0 : Int)', 0)
            self.zf, self.cf = True, False
            self.flags_known = True
            self.pc = pc + 1
        elif op == 'bt':
            w, v = V[a[0]], V[a[1]]
            self.nxt(f'{p}.bt {a[0]} {a[1]} {w.lean} {v.lean} {hi} {self.mem()} {self.mem()} (by fr_lo) (by fr_hi)')
            self.cf = bool((w.rep % 2 ** 64 >> (v.rep % 64)) & 1)
            self.pc = pc + 1
        elif op == 'cmprm':
            v = V[a[0]]
            off = int(re.search(r'\d+', a[1]).group(0))
            wv = self.rodata[off // 8]
            self.nxt(f'{p}.cmprm {a[0]} {off} {v.lean} {hi} (by decide) (by decide) {self.mem()} (by fr_lo) (by fr_hi)')
            self.zf_lean = f'BitVec.ofInt 64 {v.lean} = rodata.getD (({off} : Int) / 8).toNat 0'
            self.zf, self.cf = v.rep == wv, v.rep < wv
            self.flags_known = v.py is not None
            self.pc = pc + 1
        elif op in ('nop', 'vzeroupper'):
            self.nxt(f'{p}.nop (Or.{"inl" if op == "nop" else "inr"} {hi})')
            self.pc = pc + 1
        elif op == 'jmp':
            self.nxt(f'{p}.jmp {a[0]} {hi}')
            self.pc = a[0]
        elif op == 'jcc':
            taken = self.decide(a[0])
            tgt = a[1] if taken else pc + 1
            self.nxt(f'({p}.jcc .{a[0]} {a[1]} {hi}).pc_congr (pc\' := {tgt}) (by rw [{"if_pos" if taken else "if_neg"} (by fr_cond)])')
            self.pc = tgt
        elif op == 'jcct':
            taken = self.decide(a[0])
            if taken:
                return 'tail', (a[0], a[1], hi)
            self.nxt(f'{p}.jcct_not .{a[0]} "{a[1]}" {hi} (by fr_cond)')
            self.pc = pc + 1
        else:
            raise AssertionError(('not a count step', pc, self.prog[pc]))
        return 'ok', None

    def decide(self, c):
        assert self.zf is not None and self.cf is not None, (self.pc, c, self.zf, self.cf)
        return X.cond(c, self.zf, self.cf)



def parse_inv(path, idx):
    """the conjuncts of `Inv<idx>` in a generated Invs.lean"""
    txt = open(path).read()
    m = re.search(rf'^def Inv{idx} \(env : Nat → BitVec 64\) \(A : Fin \d+ → Spec.State\) : Prop :=\n(.*?)\n\n', txt, re.S | re.M)
    body = m.group(1).strip()
    conj = [c.strip() for c in body.split(' ∧\n')]
    res = []
    for c in conj:
        mm = re.match(r'^env \(memVar rOutput \(Int.ofNat \(' + str(OW) + r' \* (\d+) \+ (\d+)\)\)\) = \(specQuantity \(A (\d+)\) (\d+)\)\.rotateLeft (\d+)$', c)
        if mm:
            res.append(('out', int(mm.group(1)), int(mm.group(2)), int(mm.group(3)), int(mm.group(4)), int(mm.group(5))))
            continue
        res.append(('other', c))
    return res


def sc_gd(seg_path, idx):
    """the general registers (gd) of the closed state `sc<idx>` in a generated Seg.lean / Slice file"""
    txt = open(seg_path).read()
    m = re.search(rf'^def sc{idx} : State \(BitVec 64\) := (.*)$', txt, re.M)
    gds = re.findall(r'#v\[((?:0x[0-9a-f]+#64, )*0x[0-9a-f]+#64)\]', m.group(1))
    return [int(x.split('#')[0], 16) for x in gds[0].split(', ')]


def sc_pc(seg_path, idx):
    """the pc of the closed state `sc<idx>`"""
    txt = open(seg_path).read()
    m = re.search(rf'^def sc{idx} : State \(BitVec 64\) := (.*)$', txt, re.M)
    mm = re.search(r'\(memLit \[.*?\]\) (\d+) (\d+) (?:true|false) (?:true|false) ', m.group(1))
    return int(mm.group(1))


def ptr_off(word):
    return word & 0x00ffffffffffffff


def inv0_text(name, G, cnt, nodes):
    consts = ', '.join(f'absorbNode_lane{k} _' for n in nodes for k in range(IW, 25))
    return f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
/-- The input invariant of `{G}` at node `m`, from the message. -/
theorem inv0_{name} (input : Int → BitVec 64) (S : State (BitVec 64)) (m : Nat) (hin : ∀ q, S.mem rInput q = input q) :
    {G}.Inv0 (fun i => envOf S ((rho m).var i)) (fun n => absorbNode (nodeWords input (m + n.val))) := by
  have key : ∀ q : Int, envOf S ((rho m).var (memVar rInput q)) = input (q + {IW} * (m : Int)) := by
    intro q; rw [rho_var_in, envOf_mem, hin]
  refine ⟨{', '.join(['?_'] * (IW * len(nodes)))}, {consts}⟩
  all_goals
    show envOf S ((rho m).var (memVar rInput _)) = _
    rw [key]
    simp only [specQuantity, specQuantity0, specQuantityCol, Nat.reduceLT, ↓reduceIte, Nat.reduceSub, Nat.reduceDiv,
      Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul, absorbNode_lane0, absorbNode_lane1, absorbNode_lane2,
      absorbNode_lane3, absorbNode_lane4, absorbNode_lane5, absorbNode_lane6, absorbNode_lane7, {'absorbNode_lane8, absorbNode_lane9, ' if K320 else ''}nodeWords, rotl0]
    congr 1
    simp only [Int.ofNat_eq_coe]
    omega

"""


def digest_text(name, G, Kx, cnt, nodes, outs, mid_round=None):
    """digests of `nodes` (plan node indices) from `G.Inv<Kx>`; `mid_round`: the plan starts at that round
    (`aat` with an offset), else at round 0"""
    idx = {}
    for j, o in enumerate(outs):
        if o[0] == 'out':
            idx[(o[1], o[2])] = (j, o[3], o[4], o[5])
    for n in nodes:
        for ww in range(OW):
            j, an, kind, rot = idx[(n, ww)]
            assert an == n and kind == ww and rot == 0, (n, ww, idx[(n, ww)])
    names = ', '.join(f'h{j}' for j in range(len(outs)))
    b0 = nodes[0]
    hyp = (f"(X A : Fin {cnt} → Spec.State) (hX : ∀ n : Fin {cnt}, X n = absorbNode (nodeWords input (m + n.val)))\n"
           f"    (hA : ∀ n : Fin {cnt}, n.val < {nodes[-1] + 1} → {nodes[0]} ≤ n.val → A n = Spec.rounds {mid_round} (X n))") if mid_round is not None else \
          (f"(A : Fin {cnt} → Spec.State) (hX : ∀ n : Fin {cnt}, A n = absorbNode (nodeWords input (m + n.val)))")
    t = f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
/-- The digests at the end of `{G}`. -/
theorem digest_{name} (input : Int → BitVec 64) (T : State (BitVec 64)) (m : Nat) {hyp}
    (h : {G}.Inv{Kx} (fun i => envOf T ((rho m).var i)) ({G}.AAt A {Kx})) :
    ∀ n, n < {len(nodes)} → Digest input T (m + {b0} + n) := by
  obtain ⟨{names}⟩ := h
  have key : ∀ n w : Nat, envOf T ((rho m).var (memVar rOutput (Int.ofNat ({OW} * n + w)))) =
      T.mem rOutput (Int.ofNat ({OW} * (m + n) + w)) := by
    intro n w; rw [rho_var_out, envOf_mem]; congr 1; simp only [Int.ofNat_eq_coe]; omega
  intro n hn
"""
    for i, n in enumerate(nodes):
        aat = (f"{G}.aat_{n} X A (hA _ (by decide) (by decide))") if mid_round is not None else f"{G}.aat_{n} A"
        Xn = 'X' if mid_round is not None else 'A'
        t += f"""  by_cases e{i} : n = {i}
  · subst e{i}
    show Digest input T (m + {n})
    have hr : {G}.AAt A {Kx} ⟨{n}, by decide⟩ = Spec.rounds 24 ({Xn} ⟨{n}, by decide⟩) := {aat}
    have hw : ∀ w : Nat, w < {OW} → T.mem rOutput (Int.ofNat ({OW} * (m + {n}) + w)) =
        L ({G}.AAt A {Kx} ⟨{n}, by decide⟩) w := by
      intro w hw
      rw [← key {n} w]
      rcases w with {' | '.join(['_'] * OW)} | w
""" + ''.join(f"""      · have := h{idx[(n, ww)][0]}; simp only [specQuantity, specQuantity0, specQuantityCol, Nat.reduceLT, ↓reduceIte, Nat.reduceSub,
          Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul, rotl0] at this; exact this
""" for ww in range(OW)) + f"""      · omega
    intro w i hw' hi
    rw [hw w hw', hr, hX, absorbNode_keccak, squeezeByte_eq]
    have e1 : (8 * w + i) / 8 = w := by omega
    have e2 : (8 * w + i) % 8 = i := by omega
    rw [e1, e2]
    simp only [Spec.keccakF, Fin.val_mk]
"""
    t += "  omega\n\n"
    return t


def thresh_transform(text, lib, d, segnames):
    """the glue for every value `v` of the threshold word 112 (`setWord rodata 112 v`)"""
    W = '(setWord rodata 112 v)'
    t = text
    t = t.replace(f'namespace Keccaktree.Kernels.{d}.All', f'namespace Keccaktree.Kernels.{d}.AllV')
    t = t.replace(f'end Keccaktree.Kernels.{d}.All', f'end Keccaktree.Kernels.{d}.AllV')
    t = re.sub(r'import Keccaktree\.Kernels\.(\w+)\.(Gen\w+)\.Seg', r'import Keccaktree.Kernels.\1.\2.PathW', t)
    t = t.replace('abbrev DoneK := Done rodata prog targets', f'abbrev DoneK (v : Nat) := Done {W} prog targets')
    t = t.replace('DoneK off', 'DoneK v off')
    t = t.replace(' rodata prog', f' {W} prog')
    # segment runs under the image (`factsV`); their results are restated with the default bundle's closed
    # fields (so every closed check stays decidable)
    t = re.sub(r'(Gen\w+)\.facts_rdx', r'\1.factsV_rdx v', t)
    out_ = []
    for ln in t.split('\n'):
        m = re.match(r'^(\s*)obtain ⟨(\w+), (\w+)⟩ := (Gen\w+)\.facts\.run (.*)$', ln)
        if m:
            ind_, a_, b_, g_, rest_ = m.groups()
            out_.append(f'{ind_}obtain ⟨{a_}, {b_}⟩ := ({g_}.factsV v).run {rest_}')
            out_.append(f'{ind_}simp only [{g_}.factsV_ctlK, {g_}.factsV_scK, {g_}.factsV_len] at {a_} {b_}')
            continue
        m = re.match(r"^(\s*)have ([\w']+) := (.*)\.seg('?) (Gen\w+)\.facts (.*)\(by wok_out (Gen\w+)\.facts\)$", ln)
        if m:
            ind_, h_, base_, pr_, g_, rest_, g2_ = m.groups()
            out_.append(f'{ind_}have {h_} := {base_}.seg{pr_} ({g_}.factsV v) {rest_}(by wok_out2 {g_}.factsV {g_}.facts)')
            out_.append(f'{ind_}simp only [{g_}.factsV_len] at {h_}')
            continue
        out_.append(ln)
    t = '\n'.join(out_)
    # data lemmas: the default-image segment facts, moved to the image by `run_agree`
    t = t.replace('  rw [← sr1.1] at da\n', '  rw [← sr1.1] at da\n  rw [← GBA.run_agree _ (agree_setWord rodata 112 v) _ hρ hw S hcut hI.ok] at da\n')
    t = t.replace('  rw [← sr2.1] at db\n', '  rw [← sr2.1] at db\n  rw [← GenBb.run_agree _ (agree_setWord rodata 112 v) _ hρ hw _ cut2 ok1] at db\n')
    t = t.replace('  rw [← sr.1] at dx\n', '  rw [← sr.1] at dx\n  rw [← GX.run_agree _ (agree_setWord rodata 112 v) (rho m) (rho_ok m) (rho_within m hmb) U hcut hI.ok] at dx\n')
    # fill in the segment names of the inserted lines from the nearest `have sr*` above
    out = []
    lastG = None
    for ln in t.split('\n'):
        m = re.search(r'have sr1? := (Gen\w+)\.seg_run', ln)
        if m:
            lastG = m.group(1)
        ln = ln.replace('GBA.run_agree', f'{lastG}.run_agree').replace('GX.run_agree', f'{lastG}.run_agree')
        out.append(ln)
    t = '\n'.join(out)
    # every lemma of the control flow takes the threshold value
    for nm in ['exit_\\w+', 'body_\\w+', 'afterB_step', 'afterB', 'afterP_\\w+']:
        t = re.sub(rf'theorem ({nm}) \(', r'theorem \1 (v : Nat) (hv64 : v < 2 ^ 64) (', t)
        t = re.sub(rf'(?<![\w.])({nm}) off ', r'\1 v hv64 off ', t)
    t = t.replace('theorem norm_thm :', 'theorem norm_thm (v : Nat) (hv64 : v < 2 ^ 64) :')

    t = t.replace('macro "wok_in"', 'macro "wok_out2 " g:ident h:ident : tactic => `(tactic| (intro q hq; simp only [$g:ident, $h:ident]; first | rfl | (simp [rOutput, rInput, rStack] <;> omega)))\nmacro "wok_in"')
    t = t.replace('import Keccaktree.Asm.X86Kernel', 'import Keccaktree.Asm.X86Thresh')
    lib = lib.replace(f'import Keccaktree.Kernels.{d}.All', f'import Keccaktree.Kernels.{d}.AllV')
    lib = lib.replace(f'namespace Keccaktree.Kernels.{d}.Lib', f'namespace Keccaktree.Kernels.{d}.LibV')
    lib = lib.replace(f'end Keccaktree.Kernels.{d}.Lib', f'end Keccaktree.Kernels.{d}.LibV')
    lib = lib.replace('def kernel :', '/-- The kernel under the threshold value `v` (word 112). -/\ndef kernel (v : Nat) (hv64 : v < 2 ^ 64) :')
    lib = lib.replace('All.targets rodata prog', 'AllV.targets (setWord rodata 112 v) prog')
    lib = lib.replace('All.steps', 'AllV.steps').replace('All.norm_thm', '(AllV.norm_thm v hv64)')
    return t, lib


def main():
    kernel = sys.argv[1]
    # Win64 (`win_<k>`, lib/windows_amd64): the count is in r8 through the entry policy and the prologue moves it to
    # rdx (`facts_rdx` of the prologue: rdx at its end = r8 at its start); the hand-over registers are r8 / rdx / rcx;
    # the statement layer is `LibWin64`, the shared lemmas `X86KW` (Asm/X86KernelWin.lean).  Default: unchanged output.
    WIN = X.is_win(kernel); kb = X.kbase(kernel); CR = X.cnt0(kernel)
    KNS, KMOD, LNS, ENT_T = ('X86KW', 'X86KernelWin', 'LibWin64', 'EntryWin') if WIN else ('X86K', 'X86Kernel', 'LibX86', 'EntryX86')
    # keccak320 twin: the K320 copies of these modules; library shape and per-kernel forms of the keccak256 kernel
    assert K320 == X.is_k320(kernel), 'KT320=1 goes with a k320_<k> kernel name'
    kl = X.k256(kernel) if K320 else kernel
    AQ = 'K320.' if K320 else ''
    if K320: KNS, KMOD, LNS, kb = 'K320.' + KNS, 'K320.' + KMOD, 'K320.' + LNS, X.k256(kernel)
    A = json.load(open(os.path.join(HERE, f'plans/{kernel}_all.json')))
    prog, entry, rodata = X.load_prog(kernel)
    N, d = A['N'], A['dir']
    segs = A['segments']
    # the default image never reaches the threshold-only exits (`patch`): they belong to THRESH mode
    exits = [ex for ex in A['exits'] if THRESH or not ex.get('patch')]
    segs = {k_: v_ for k_, v_ in segs.items() if not k_.startswith('X') or k_ in {ex['name'] for ex in exits}}
    used = set(ex['term'][1] for ex in exits if ex['term'][0] != 'ret')
    # the entry policy's conditional tail calls
    for i_, ins in enumerate(prog):
        op_, a_ = X.parse(ins)
        if op_ in ('jcct', 'tailcall'):
            used.add(a_[-1])
    shape = open(os.path.join(HERE, 'Keccaktree/Asm/LibShapes.lean')).read()  # the shapes of the shipped library
    m_ = re.search(r'\(sym "' + kb + r'", (\d+), \[(.*?)\]\)', shape)
    rank = int(m_.group(1))
    targets = [SYM(t) for t in re.findall(r'sym "(\w+)"', m_.group(2))]
    assert set(targets) == used, (targets, used)
    kdir = os.path.join(HERE, f'Keccaktree/Kernels/{d.replace(chr(46), chr(47))}')
    gen = lambda n: f'Gen{n}'
    ba_names = sorted(n for n in segs if n.startswith('Ba'))
    p_names = sorted(n for n in segs if n.startswith('P'))
    nslices = {n: segs[n]['slices'] for n in segs}
    K = lambda n: nslices[n]
    exnames = [ex['name'] for ex in exits]
    L = []
    w = L.append
    w(''.join(f'import Keccaktree.Kernels.{d}.Gen{n}.Seg\n' for n in sorted(segs)))
    w(f"""import Keccaktree.Asm.{KMOD}
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
/-! GENERATED by lean/x86_glue.py; do not edit.
# `{SYM(kb)}` on any number of nodes

From the generated segments (prologue `P*`, loop body `Ba*` + `Bb`, exits `X*`) and the frame's count
steps (`Fr`): `norm_thm`, the kernel's `{LNS}.NormThm` (every count, from a fresh call). -/
namespace Keccaktree.Kernels.{d}.All
open Keccaktree.Asm Keccaktree.Asm.X86 Keccaktree.Asm.{KNS} Keccaktree.Asm.{LNS} Keccaktree.Proof Keccak
open Keccaktree.Kernels.{d} (prog rodata)

/-- The kernels it may hand over to. -/
def targets : List String := {json.dumps(targets)}

macro "fr_lo" : tactic => `(tactic| first | decide | omega)
macro "fr_hi" : tactic => `(tactic| first | decide | (rw [show (2 : Int) ^ 55 = 36028797018963968 from rfl]; omega))
macro "fr_eq" : tactic => `(tactic| first | decide +kernel | (rw [decide_eq_true (by omega)]; decide +kernel) | (rw [decide_eq_false (by omega)]; decide +kernel))
macro "wok_in" : tactic => `(tactic| (intro q; rfl))
macro "wok_out " g:ident : tactic => `(tactic| (intro q hq; simp only [$g:ident]; first | rfl | (simp [rOutput, rInput, rStack] <;> omega)))

abbrev DoneK := Done rodata prog targets
""")
    # ------------------------------------------------------------------ exits
    XM = 0
    for ex in exits:
        nm = ex['name']; G = gen(nm); seg = segs[nm]
        kx = K(nm)
        segp = os.path.join(kdir, G, 'Seg.lean')
        gd0 = sc_gd(os.path.join(kdir, G, 'Slice0.lean'), 0)
        rem0 = ex['vals'].get('2')
        b0 = ex['src']['count'] - rem0 if rem0 is not None else 0
        nodes = seg['nodes']
        h = len(nodes)
        if nodes:
            assert nodes[0] == b0 and nodes == list(range(b0, b0 + h)), (nm, nodes, b0)
            outsx = parse_inv(os.path.join(kdir, G, 'Invs.lean'), kx)
            w(inv0_text(nm, G, seg['count'], nodes))
            w(digest_text(nm, G, kx, seg['count'], nodes, outsx))
            data = f"""  have sr := {G}.seg_run (rho m) (rho_ok m) (rho_within m hmb) U hcut hI.ok
  have dx := {G}.seg_data (rho m) (rho_ok m) (rho_within m hmb) U hcut hI.ok _ (inv0_{nm} input U m hI.inp)
  rw [← sr.1] at dx
  have dg := digest_{nm} input _ m (fun n => absorbNode (nodeWords input (m + n.val))) (fun _ => rfl) (by exact dx)
  have hI' := hI.seg' {G}.facts m {b0} (by omega) hmb hcut (by wok_in) (by wok_out {G}.facts)
  have hdig : ∀ n, n < done + {h} → Digest input (X86.isa.run rodata prog {G}.facts.len U) (off + n) := by
    intro n hn
    by_cases hn' : n < done
    · exact hI'.dig n hn'
    · have := dg (n - done) (by omega)
      rw [show m + {b0} + (n - done) = off + n by omega] at this
      exact this
"""
        elif kl in LEGACY and b0 == 0:
            # the form avx2_x2 was proved with (committed glue unchanged)
            data = f"""  have hI' := hI.seg {G}.facts m (by omega) hmb hcut (by wok_in) (by wok_out {G}.facts)
  have hdig : ∀ n, n < done + 0 → Digest input (X86.isa.run rodata prog {G}.facts.len U) (off + n) :=
    fun n hn => hI'.dig n (by omega)
"""
        else:
            data = f"""  have hI' := hI.seg' {G}.facts m {b0} (by omega) hmb hcut (by wok_in) (by wok_out {G}.facts)
  have hdig : ∀ n, n < done + 0 → Digest input (X86.isa.run rodata prog {G}.facts.len U) (off + n) :=
    fun n hn => hI'.dig n (by omega)
"""
        if ex['term'][0] == 'ret':
            w(f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
/-- Exit `{nm}` (from instruction {ex['pc']}): its segment, then `ret` at depth 0; every node is done. -/
theorem exit_{nm} (off c : Nat) (input : Int → BitVec 64) (S0 U : State (BitVec 64)) (done m : Nat)
    (hcut : relocState (rho m) (cutOf {G}.facts.ctl0 {G}.facts.sc0) = cutOf {G}.facts.ctl0 U)
    (hI : Inv off c input S0 U done) (hmd : off + done = m + {b0}) (hb : {NB} * (off + c) ≤ 2 ^ 54) (hc : done + {h} = c) :
    DoneK off c input S0 U ({G}.facts.len + 1) := by
  have hmb : {NB} * m ≤ 2 ^ 54 := by omega
  obtain ⟨hok, hcutK⟩ := {G}.facts.run (rho m) (rho_ok m) (rho_within m hmb) U hcut hI.ok
{data}  have fK := cut_fields _ _ _ _ hcutK
  have hr := run_ret0 rodata prog _ hok.2.1 (by rw [fK.2.2.2.2.2.2.2.1]; decide +kernel)
    (fK.2.2.2.2.2.2.2.2.trans (by decide +kernel))
  have hr2 : X86.isa.run rodata prog ({G}.facts.len + 1) U =
      {{ X86.isa.run rodata prog {G}.facts.len U with halted := true }} := by rw [Isa.run_add, hr]
  apply Done.mono (k := {G}.facts.len + 1 + 0) _ (by omega)
  apply Done.run hr2
  intro n _
  rw [Isa.run_halted _ _ _ _ _ rfl]
  exact ⟨rfl, hok.1, fun q hq => hI'.pre q hq, Or.inl ⟨hok.2.2, fun n hn => hdig n (by omega)⟩⟩

""")
        else:
            kind, name = ex['term']
            gdK = sc_gd(segp, kx)
            RC_, RI_, RO_ = (8, 2, 1) if WIN else (2, 6, 7)   # hand-over registers: count, input, output
            r = gdK[RC_]
            bK = ptr_off(gdK[RI_]) // NB
            assert ptr_off(gdK[RO_]) == DB * bK
            assert bK - b0 == h, (nm, bK, b0, h)
            sym = name if name.startswith('keccaktree_') else SYM(name)
            if kind == 'tailcall':
                term = f"run_tail rodata prog _ hok.2.1 \"{sym}\" (by rw [fK.2.2.2.2.2.2.2.1]; decide +kernel)"
            else:
                tpc = sc_pc(segp, kx)
                top, ta = X.parse(prog[tpc])
                assert top == 'jcct', (nm, tpc, prog[tpc])
                term = (f"run_jcct rodata prog _ hok.2.1 .{ta[0]} \"{sym}\" (by rw [fK.2.2.2.2.2.2.2.1]; decide +kernel) "
                        f"(by rw [fK.2.2.1, fK.2.2.2.1]; decide +kernel)")
            w(f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
/-- Exit `{nm}` (from instruction {ex['pc']}): its segment, then the tail call to `{sym}` with {r} nodes. -/
theorem exit_{nm} (off c : Nat) (input : Int → BitVec 64) (S0 U : State (BitVec 64)) (done m : Nat)
    (hcut : relocState (rho m) (cutOf {G}.facts.ctl0 {G}.facts.sc0) = cutOf {G}.facts.ctl0 U)
    (hI : Inv off c input S0 U done) (hmd : off + done = m + {b0}) (hb : {NB} * (off + c) ≤ 2 ^ 54)
    (hc : done + {bK - b0} + {r} = c) :
    DoneK off c input S0 U ({G}.facts.len + 1) := by
  have hmb : {NB} * m ≤ 2 ^ 54 := by omega
  obtain ⟨hok, hcutK⟩ := {G}.facts.run (rho m) (rho_ok m) (rho_within m hmb) U hcut hI.ok
{data}  have fK := cut_fields _ _ _ _ hcutK
  have hr := {term}
  have hr2 : X86.isa.run rodata prog ({G}.facts.len + 1) U =
      {{ X86.isa.run rodata prog {G}.facts.len U with halted := true, tail := some "{sym}" }} := by rw [Isa.run_add, hr]
  apply Done.mono (k := {G}.facts.len + 1 + 0) _ (by omega)
  apply Done.run hr2
  intro n _
  rw [Isa.run_halted _ _ _ _ _ rfl]
  refine ⟨rfl, hok.1, fun q hq => hI'.pre q hq, Or.inr ⟨"{sym}", done + {bK - b0}, rfl, by decide, by omega,
    fun n hn => hdig n (by omega), ?_⟩⟩
  · have he := handover m {G}.facts.ctlK {G}.facts.scK (X86.isa.run rodata prog {G}.facts.len U)
      {{ {{ X86.isa.run rodata prog {G}.facts.len U with halted := true, tail := some "{sym}" }} with halted := false, tail := none }}
      input hcutK {r} {bK}
      (by decide +kernel) ⟨rfl, rfl, rfl, rfl, hok.1, rfl, rfl⟩ hI'.inp
    rw [show m + {bK} = off + (done + {bK - b0}) by omega, show {r} = c - (done + {bK - b0}) by omega] at he
    exact ⟨he, by omega⟩

""")
        XM = max(XM, ex['len'] + 1)
    XM += 40
    # ------------------------------------------------------------------ body
    Kb = K('Bb')
    cntB = 2 * N
    outs = parse_inv(os.path.join(kdir, 'GenBb', 'Invs.lean'), Kb)
    plan_ba = json.load(open(os.path.join(HERE, f'plans/{kernel}_{ba_names[0]}.json')))
    rW = plan_ba['rounds'][-1][0]
    w(digest_text('Bb', 'GenBb', Kb, cntB, list(range(N)), outs, mid_round=rW))
    for nm in ba_names:
        G = gen(nm)
        ka = K(nm)
        w(inv0_text(nm, G, cntB, list(range(N))))
        w(f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
/-- **One loop iteration** (flag variant `{nm}`): from the loop head at node `off + done`, the body hashes
nodes `done .. done + {N}` and stops before the loop control, the count register unchanged. -/
theorem body_{nm} (off c : Nat) (input : Int → BitVec 64) (S0 S : State (BitVec 64)) (done : Nat)
    (hcut : relocState (rho (off + done)) (cutOf {G}.facts.ctl0 {G}.facts.sc0) = cutOf {G}.facts.ctl0 S)
    (hI : Inv off c input S0 S done) (hb : {NB} * (off + done + {N}) ≤ 2 ^ 54) :
    relocState (rho (off + done)) (cutOf GenBb.facts.ctlK GenBb.facts.scK) =
      cutOf GenBb.facts.ctlK (X86.isa.run rodata prog ({G}.facts.len + GenBb.facts.len) S) ∧
    Inv off c input S0 (X86.isa.run rodata prog ({G}.facts.len + GenBb.facts.len) S) (done + {N}) ∧
    envOf (X86.isa.run rodata prog ({G}.facts.len + GenBb.facts.len) S) 258 = envOf S 258 := by
  have hmb : {NB} * (off + done) ≤ 2 ^ 54 := by omega
  have hρ := rho_ok (off + done)
  have hw := rho_within (off + done) hmb
  obtain ⟨ok1, cut1⟩ := {G}.facts.run _ hρ hw S hcut hI.ok
  have sr1 := {G}.seg_run _ hρ hw S hcut hI.ok
  have da := {G}.seg_data _ hρ hw S hcut hI.ok _ (inv0_{nm} input S (off + done) hI.inp)
  rw [← sr1.1] at da
  have cut2 := seg_chain {G}.facts GenBb.facts _ hρ _ cut1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨ok2, cut3⟩ := GenBb.facts.run _ hρ hw _ cut2 ok1
  have sr2 := GenBb.seg_run _ hρ hw _ cut2 ok1
  have db := GenBb.seg_data _ hρ hw _ cut2 ok1 ({G}.AAt (fun n => absorbNode (nodeWords input (off + done + n.val))) {ka}) (by exact da)
  rw [← sr2.1] at db
  have dg := digest_Bb input _ (off + done) (fun n => absorbNode (nodeWords input (off + done + n.val)))
    ({G}.AAt (fun n => absorbNode (nodeWords input (off + done + n.val))) {ka}) (fun _ => rfl) (fun n => match n with
""" + ''.join(f"""    | ⟨{n}, _⟩ => fun _ _ => {G}.aat_{n} _
""" for n in range(N)) + f"""    | ⟨n + {N}, _⟩ => fun h1 _ => absurd h1 (by simp only [Fin.val_mk]; omega)) (by exact db)
  have I1 := hI.seg {G}.facts (off + done) (by omega) hmb hcut (by wok_in) (by wok_out {G}.facts)
  have I2 := I1.seg GenBb.facts (off + done) (by omega) hmb cut2 (by wok_in) (by wok_out GenBb.facts)
  rw [Isa.run_add]
  refine ⟨cut3, ⟨I2.ok, I2.inp, I2.pre, fun n hn => ?_⟩, ?_⟩
  · by_cases hn' : n < done
    · exact I2.dig n hn'
    · have := dg (n - done) (by omega)
      rw [show off + done + 0 + (n - done) = off + n by omega] at this
      exact this
  · exact (GenBb.facts_rdx _ hρ hw _ cut2 ok1).trans ({G}.facts_rdx _ hρ hw _ hcut hI.ok)

""")
    # ------------------------------------------------------------------ loop control and dispatch
    lens = {}
    for nm in sorted(segs):
        # segment lengths (closed): from the plan (end - start)
        lens[nm] = segs[nm]['end'] - segs[nm]['start']
    for nm in sorted(segs):
        w(f"""theorem len_{nm} : Gen{nm}.facts.len = {lens[nm]} := by decide +kernel
""")
    LBa = lens[ba_names[0]]
    assert all(lens[n] == LBa for n in ba_names)
    LI = 16 + LBa + lens['Bb']
    H, C = A['H'], A['C']

    w(f"""
/-- Steps per loop iteration (control, body). -/
def LI : Nat := {LI}
/-- Steps after the last iteration (dispatch, exit). -/
def XM : Nat := {XM}
""")
    exit_by_key = {(ex['pc'], tuple(sorted((int(k), v) for k, v in ex['vals'].items())), tuple(ex['flags']), ex.get('kset', False)): ex for ex in exits}

    def run_chain(out, ind, fname, vals, pc, zf, cf, stop_pcs, subst=None):
        """emit count steps from `pc` until a non-count instruction; returns (chain, kind, info)"""
        ch = FrChain(prog, rodata, fname, out, ind)
        ch.vals = dict(vals); ch.pc = pc; ch.zf, ch.cf = zf, cf
        while True:
            if ch.pc in stop_pcs:
                return ch, 'stop', ch.pc
            if X.fr_step(prog, rodata, ch.pc, {k: v.rep for k, v in ch.vals.items()}, bool(ch.zf), bool(ch.cf)) is None:
                return ch, 'exit', ch.pc
            kind, info = ch.step()
            if kind == 'tail':
                return ch, 'tail', info
            if subst and ch.i in subst:
                for (expr, litv, reg) in subst[ch.i]:
                    ch.emit(f'have hv{ch.i} : {expr} = {lit(litv)} := by omega')
                    ch.emit(f'rw [hv{ch.i}] at {ch.cur()}')
                    ch.vals[reg] = Val(lit(litv), litv)

    def scK_moved(dn):
        """the loop control's cut moved by `dn` nodes: its input/output pointer control words shifted"""
        seg = open(os.path.join(kdir, 'GenBb/Seg.lean')).read()
        ck = re.search(r'^  ctlK := (ctl\d+)$', seg, re.M).group(1); sk = re.search(r'^  scK := (sc\d+)$', seg, re.M).group(1)
        ctl = json.loads(re.search(rf'^def {ck} : List Nat := (.*)$', seg, re.M).group(1))
        sc = re.search(rf'^def {sk} : State \(BitVec 64\) := (.*)$', seg, re.M).group(1)
        gd = re.findall(r'#v\[([^\]]*)\]', sc)[1].split(', ')
        assert len(gd) == 32, len(gd)
        for n in range(32):
            if 256 + n not in ctl:
                continue
            w = int(gd[n].replace('#64', ''), 16)
            r, off_ = w >> 56, w & ((1 << 56) - 1)
            if r in (1, 2):
                gd[n] = hex((r << 56) | (off_ + (NB if r == 1 else DB) * dn)) + '#64'
        return '{ GenBb.facts.scK with gd := #v[' + ', '.join(gd) + '] }'

    def emit_exit_call(out, ind, ch, prev_cut, prev_m, prev_base, done_expr, Tn, cnt_expr):
        """from the end of a count-step chain at an exit's first instruction: Fr.cut and the exit lemma"""
        key = (ch.pc, tuple(sorted((k, v.py) for k, v in ch.vals.items() if k in (0, 1, 2) and v.py is not None)),
               (bool(ch.zf), bool(ch.cf)))
        ex = None
        for (pc_, vals_, fl_, _ks), e in exit_by_key.items():
            if pc_ == ch.pc and fl_ == key[2] and all(ch.vals.get(k) is not None and ch.vals[k].py == v for k, v in vals_) \
                    and bool(e.get('kset', False)) == bool(cnt_expr):
                ex = e
        assert ex is not None, ('no exit for', key)
        nm = ex['name']; G = gen(nm)
        rem0 = ex['vals'].get('2'); b0 = ex['src']['count'] - rem0
        sig = prev_base - b0
        o = lambda t: out.append(' ' * ind + t)
        if sig < 0:
            # the exit's segment was recorded after more batches than this point (the counts that would reach
            # it after fewer batches are handed to another kernel at the entry, `hE`: c ≠ …): k ≥ j here, and
            # the loop control's cut is first moved by j batches (relocState_cutOf with the moved pointers)
            assert prev_cut == 'hcut' and prev_m == f'(off + {N} * k)' and (-sig) % N == 0, (prev_cut, prev_m, sig)
            j = (-sig) // N
            o(f'have hkj : {j} ≤ k := by omega')
            o(f'have hrj := relocState_cutOf (rho {-sig}) GenBb.facts.ctlK GenBb.facts.scK ({scK_moved(-sig)})')
            o(f'  (by decide +kernel) (by decide +kernel) ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩')
            o(f'have hcutj : relocState (rho (off + {N} * (k - {j}))) (cutOf GenBb.facts.ctlK ({scK_moved(-sig)})) = cutOf GenBb.facts.ctlK T := by')
            o(f'  rw [← hrj, relocState_add _ _ (rho_ok _) (rho_ok _), rho_add, show off + {N} * (k - {j}) + {-sig} = off + {N} * k by omega]')
            o(f'  exact hcut')
            prev_m, prev_cut, sig = f'(off + {N} * (k - {j}))', 'hcutj', 0
        o(f'have hx := Fr.cut (rho_ok {prev_m}) (rho_ok {sig}) _ {G}.facts.ctl0 _ {G}.facts.sc0')
        o(f'  (PreCut.of_cut _ (rho_ok _) _ _ _ {prev_cut}) {ch.cur()} {fixed_of(ch)} (by simp [setVal]) (by decide +kernel) (by decide +kernel)')
        o(f'  (by fr_eq) (by fr_eq) (by decide +kernel)')
        o(f'rw [rho_add] at hx')
        if ex['term'][0] == 'ret':
            hc = '(by omega)'
        else:
            hc = '(by omega)'
        o(f'have hd := exit_{nm} off c input S0 _ ({done_expr}) _ hx (hI.fr {ch.cur()}) (by omega) hb {hc}')
        o(f'rw [len_{nm}] at hd')
        o(f'exact (Done.run rfl hd).mono (by unfold XM LI; omega)')
        return ex

    def path_from(pc0, y_rdx, stop):
        """count-step path (pcs) from pc0 with rdx = y_rdx, until `stop` (H), a non-count instruction or a tail"""
        ch = FrChain(prog, rodata, 'x', [], 0)
        ch.vals = {2: Val('y', y_rdx)}; ch.pc = pc0
        pcs = []
        while ch.pc != stop and X.fr_step(prog, rodata, ch.pc, {k_: v.rep for k_, v in ch.vals.items()}, bool(ch.zf), bool(ch.cf)) is not None:
            pcs.append(ch.pc)
            k_, _ = ch.step()
            if k_ == 'tail':
                return pcs + ['tail']
        return pcs + [ch.pc]

    def run_br(out, ind, ch, finish):
        """count steps until the loop head or a non-count instruction, then `finish`; under THRESH, the policy
        compare against the threshold word splits into the three orders of the count and the threshold"""
        import copy
        while True:
            if ch.pc == H:
                return finish(out, ind, ch, 'stop')
            if X.fr_step(prog, rodata, ch.pc, {k: v.rep for k, v in ch.vals.items()}, bool(ch.zf), bool(ch.cf)) is None:
                return finish(out, ind, ch, 'exit')
            op, a = X.parse(prog[ch.pc])
            if THRESH and op == 'cmprm':
                r = ch.vals[a[0]]
                assert r.py is not None, 'threshold compare on a symbolic count'
                ch.out = out; ch.ind = ind
                ch.step()
                fl = f'(setWord_flags rodata {r.lean} v (by fr_lo) (by fr_hi) hv64 (by decide))'
                out.append(' ' * ind + f'rw [{fl}.1, {fl}.2] at {ch.cur()}')
                out.append(' ' * ind + f'rcases Nat.lt_trichotomy v {r.py} with hvr | hvr | hvr')
                for (vr, nm) in ((r.py - 1, 'v < r'), (r.py, 'v = r'), (r.py + 1, 'v > r')):
                    b = copy.copy(ch); b.vals = dict(ch.vals)
                    b.zf, b.cf = (r.py == vr), (r.py < vr); b.flags_known = True
                    sub = []
                    b.out = sub; b.ind = ind + 2
                    run_br(sub, ind + 2, b, finish)
                    sub[0] = ' ' * ind + '· ' + sub[0].lstrip()
                    out.extend(sub)
                return
            ch.out = out; ch.ind = ind
            kind, info = ch.step()
            if kind == 'tail':
                return finish(out, ind, ch, 'tail')

    def emit_dispatch(ind, f0, E0, delta, yvar, ylo, pc0, prev_m, prev_base, done_expr, on_H, msuf='', skip=()):
        """count steps from `f0` (at pc0, rdx = E0 = yvar + delta) to the loop head or an exit, for every value of
        the Nat `yvar` ≥ ylo: literal cases below the uniform bound M, then `M ≤ yvar`"""
        out = []
        oo = lambda t, d=0: out.append(' ' * (ind + d) + t)
        big = path_from(pc0, BIG + delta, H)
        M = ylo
        for y in range(ylo, A['maxc'] + 1):
            if path_from(pc0, y + delta, H) != big:
                M = y + 1
        assert big[-1] == H, big
        if M > ylo:
            oo(f"have hcs : {' ∨ '.join([f'{yvar} = {y}' for y in range(ylo, M)] + [f'{M} ≤ {yvar}'])} := by omega")
            oo(f"rcases hcs with {' | '.join(['hy'] * (M - ylo) + ['hy'])}")
        groups = list(range(ylo, M)) + ['sym']

        def finish(o, ind2, ch, kind):
            q = lambda t: o.append(' ' * ind2 + t)
            if kind == 'stop':
                both = ('Bat' + msuf) in ba_names and ('Baf' + msuf) in ba_names
                if not ch.flags_known and both:
                    q(f"by_cases hz : {ch.zf_lean}")
                    for nm in ('Bat' + msuf, 'Baf' + msuf):
                        ch.zf = nm.startswith('Bat')
                        hl = []
                        on_H(hl, ind2 + 2, ch, nm)
                        hl[0] = ' ' * ind2 + '· ' + hl[0].lstrip()
                        o.extend(hl)
                else:
                    nm = ('Bat' if ch.zf else 'Baf') + msuf
                    if nm not in ba_names:
                        nm = [n_ for n_ in ba_names if n_.endswith(msuf) or not msuf][0]
                    on_H(o, ind2, ch, nm)
            elif kind == 'exit':
                emit_exit_call(o, ind2, ch, 'hcut', prev_m, prev_base, done_expr, 'T', bool(msuf))
            else:
                raise AssertionError(('dispatch ends in', kind))

        for y in groups:
            d0 = 2 if M > ylo else 0
            if M > ylo:
                oo("· -- " + (f"{yvar} = {y}" if y != 'sym' else f"{M} ≤ {yvar}"))
            if y in skip:
                # a count the entry policy never hands to this point (`hreach`)
                oo('exfalso; omega', d0)
                continue
            sub = []
            if y == 'sym':
                vals = {2: Val(E0, None, BIG + delta)}
            else:
                sub.append(' ' * (ind + d0) + f'have hv : {E0} = {lit(y + delta)} := by omega')
                sub.append(' ' * (ind + d0) + f'rw [hv] at {f0}')
                vals = {2: Val(lit(y + delta), y + delta)}
            ch = FrChain(prog, rodata, f0 + 'x', sub, ind + d0)
            ch.vals = dict(vals); ch.pc = pc0; ch.zf = ch.cf = None
            ch.i = 0
            ch.f0 = f0   # the 0th hypothesis is f0 itself
            run_br(sub, ind + d0, ch, finish)
            out.extend(sub)
        return out

    # the counts at the loop head that no call reaches (masked counts handed to another kernel before the batch,
    # and their predecessors): a dispatch after a batch from such a count is excluded by `hE` (avx2_x6: 9, 15).
    # Only a suggestion: every case of the dispatch that continues to the loop head proves `hE` for the next
    # iteration by `omega` from its literal count, and the entry does the same for the first one.
    U = []
    if UNREACH:
        seen = set()
        for c_ in range(A['maxc'] + 1):
            ch_ = FrChain(prog, rodata, 'x', [], 0)
            ch_.vals = {CR: Val('c', c_)}; ch_.pc = entry
            tail_ = False
            while X.fr_step(prog, rodata, ch_.pc, {k_: v_.rep for k_, v_ in ch_.vals.items()}, bool(ch_.zf), bool(ch_.cf)) is not None:
                if ch_.step()[0] == 'tail':
                    tail_ = True; break
            if tail_ or ch_.pc != A['P0']:
                continue
            v = c_; pcs = path_from(A['G'], v, H)
            while pcs[-1] == H and v >= N:
                seen.add(v)
                v -= N
                pcs = path_from(C, v + N, H)
        U = [v for v in range(N, A['maxc'] + 1) if v not in seen]
        print('unreachable loop-head counts:', U)
    # exits recorded after more than one batch (b0 > N): the counts reaching them after fewer batches must be
    # handed to another kernel at the entry; `hE` then carries c ≠ those counts (k-independent). This holds for
    # every exit, with or without `kset` (avx2_x10: X1, X10, X13, X14 are recorded at b0 = 20, counts 12 and 16
    # go to avx2_x8 at the entry); for an exit with b0 ≤ N the range below is empty.
    U0 = []
    for ex in exits:
        y_ = ex['vals'].get('2'); b0_ = ex['src']['count'] - y_
        for kk in range(N, b0_, N):
            c_ = kk + y_
            ch_ = FrChain(prog, rodata, 'x', [], 0)
            ch_.vals = {CR: Val('c', c_)}; ch_.pc = entry
            tail_ = False
            while X.fr_step(prog, rodata, ch_.pc, {k_: v_.rep for k_, v_ in ch_.vals.items()}, bool(ch_.zf), bool(ch_.cf)) is not None:
                if ch_.step()[0] == 'tail':
                    tail_ = True; break
            assert tail_, ('exit recorded after more batches, but count reaches the loop', ex['name'], c_)
            U0.append(c_)
    U0 = sorted(set(U0))
    if U0:
        print('entry-tail counts excluded after the batches:', U0)
    def hE_t(kexpr):
        return ' ∧ '.join([f'c - {N} * {kexpr} ≠ {v}' for v in U] + [f'c ≠ {v}' for v in U0])
    HE_ARG = ' (by omega)' if (U or U0) else ''
    # afterB_step: the loop control, with the continuation as a hypothesis
    L.append(f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
/-- The loop control after `k + 1` iterations: on to the next iteration (`cont`) or to an exit. -/
theorem afterB_step (off c : Nat) (input : Int → BitVec 64) (S0 : State (BitVec 64)) (hb : {NB} * (off + c) ≤ 2 ^ 54)
    (k : Nat) (T : State (BitVec 64)) (hk : {N} * (k + 1) ≤ c)
    (hcut : relocState (rho (off + {N} * k)) (cutOf GenBb.facts.ctlK GenBb.facts.scK) = cutOf GenBb.facts.ctlK T)
    (hI : Inv off c input S0 T ({N} * (k + 1))) (hrdx : T.getGD 2 = BitVec.ofInt 64 ((c : Int) - {N} * (k : Int))){f' (hE : {hE_t("k")})' if (U or U0) else ''}
    (cont : {N} ≤ c - {N} * (k + 1) → ∀ T' : State (BitVec 64),
      relocState (rho (off + {N} * (k + 1))) (cutOf GenBb.facts.ctlK GenBb.facts.scK) = cutOf GenBb.facts.ctlK T' →
      Inv off c input S0 T' ({N} * (k + 1 + 1)) → T'.getGD 2 = BitVec.ofInt 64 ((c : Int) - {N} * ((k + 1 : Nat) : Int)) →{f' ({hE_t("(k + 1)")}) →' if (U or U0) else ''}
      DoneK off c input S0 T' (LI * (c - {N} * (k + 1 + 1)) + XM)) :
    DoneK off c input S0 T (LI * (c - {N} * (k + 1)) + XM) := by
  have hc55 : (c : Int) < 36028797018963968 := by
    have : (2 : Nat) ^ 54 = 18014398509481984 := rfl
    omega
  have f0 : Fr rodata prog T 0 T.pc T.zf T.cf [(2, (c : Int) - {N} * (k : Int))] [] :=
    Fr.start T _ ((cut_fields _ _ _ _ hcut).1.trans (by decide +kernel))
      (by intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp; subst hp; exact hrdx)
      hI.ok.1 hI.ok.2.1 hI.ok.2.2
  have f0 := f0.pc_congr (pc' := {C}) ((cut_fields _ _ _ _ hcut).2.2.2.2.2.2.2.1.trans (by decide +kernel))""")
    def on_H_B(out, ind, ch, nm):
        G = gen(nm)
        e = ch.vals[2].lean
        for t in f"""have hx := Fr.cut (rho_ok (off + {N} * k)) (rho_ok {N}) _ {G}.facts.ctl0 _ {G}.facts.sc0
  (PreCut.of_cut _ (rho_ok _) _ _ _ hcut) {ch.cur()} {fixed_of(ch)} (by simp [setVal]) (by decide +kernel) (by decide +kernel) (by fr_eq) (by fr_eq) (by decide +kernel)
rw [rho_add, show off + {N} * k + {N} = off + {N} * (k + 1) by omega] at hx
obtain ⟨hc', hI', hr'⟩ := body_{nm} off c input S0 _ ({N} * (k + 1)) hx (hI.fr {ch.cur()}) (by omega)
have e2 : (X86.isa.run rodata prog (Gen{nm}.facts.len + GenBb.facts.len) (X86.isa.run rodata prog {ch.i} T)).getGD 2 =
    (X86.isa.run rodata prog {ch.i} T).getGD 2 := by
  rw [← envOf_gdVar _ 2 (by decide), ← envOf_gdVar _ 2 (by decide)]; exact hr'
have hd := cont (by omega) _ hc' hI' (by
  rw [e2, {ch.cur()}.vals (2, {e}) (by simp [setVal])]
  congr 1 <;> (try push_cast) <;> omega){HE_ARG}
rw [len_{nm}, len_Bb] at hd
exact (Done.run rfl (Done.run rfl hd)).mono (by unfold LI; omega)""".split('\n'):
            out.append(' ' * ind + t)
    L.extend(emit_dispatch(2, 'f0', f'((c : Int) - {N} * (k : Int))', N, f'c - {N} * (k + 1)', 0, C,
                           f'(off + {N} * k)', N, f'{N} * (k + 1)', on_H_B,
                           msuf='m' if any(n_.endswith('m') for n_ in ba_names) else '',
                           skip=set(v - N for v in U)))
    L.append('')
    w(f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
/-- **The loop**: from the loop control after `k + 1` iterations (count register `c - {N}k`), every run of
`LI · (c - {N}(k+1)) + XM` steps is an outcome. -/
theorem afterB (off c : Nat) (input : Int → BitVec 64) (S0 : State (BitVec 64)) (hb : {NB} * (off + c) ≤ 2 ^ 54) :
    ∀ j k (T : State (BitVec 64)), c - {N} * (k + 1) ≤ j → {N} * (k + 1) ≤ c →
      relocState (rho (off + {N} * k)) (cutOf GenBb.facts.ctlK GenBb.facts.scK) = cutOf GenBb.facts.ctlK T →
      Inv off c input S0 T ({N} * (k + 1)) → T.getGD 2 = BitVec.ofInt 64 ((c : Int) - {N} * (k : Int)) →{f' ({hE_t("k")}) →' if (U or U0) else ''}
      DoneK off c input S0 T (LI * (c - {N} * (k + 1)) + XM) := by
  intro j
  induction j with
  | zero =>
    intro k T hj hk hcut hI hrdx{' hE' if (U or U0) else ''}
    exact afterB_step off c input S0 hb k T hk hcut hI hrdx{' hE' if (U or U0) else ''} (fun hcont => absurd hcont (by omega))
  | succ j ih =>
    intro k T hj hk hcut hI hrdx{' hE' if (U or U0) else ''}
    exact afterB_step off c input S0 hb k T hk hcut hI hrdx{' hE' if (U or U0) else ''} (fun hcont T' hcut' hI' hrdx'{" hE'" if (U or U0) else ''} =>
      ih (k + 1) T' (by omega) (by omega) hcut' hI' hrdx'{" hE'" if (U or U0) else ''})
""")

    # ------------------------------------------------------------------ after the prologue: the guard
    G_pc = A['G']
    def policy_path0(cv):
        ch = FrChain(prog, rodata, 'x', [], 0)
        ch.vals = {CR: Val('c', cv)}; ch.pc = entry
        while X.fr_step(prog, rodata, ch.pc, {k: v.rep for k, v in ch.vals.items()}, bool(ch.zf), bool(ch.cf)) is not None:
            k_, info = ch.step()
            if k_ == 'tail':
                return 'tail'
        return ch.pc
    Mlow = min(cv for cv in range(A['maxc'] + 1) if policy_path0(cv) == A['P0'])
    # counts above Mlow the entry policy sends elsewhere (e.g. avx2_x8: 5, 6 tail-call x5/x6 at the entry)
    PEXC = [cv for cv in range(Mlow, A['maxc'] + 1) if policy_path0(cv) != A['P0']]
    hreach_t = (' (hreach : ' + ' ∧ '.join(f'c ≠ {y}' for y in PEXC) + ')') if PEXC else ''
    GA = 40
    for pv in p_names:
        GP = gen(pv)
        L.append(f"""set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
/-- **After the prologue** (`{pv}`): the loop guard, then the loop or an exit. -/
theorem afterP_{pv} (off c : Nat) (input : Int → BitVec 64) (S0 T : State (BitVec 64)) (hb : {NB} * (off + c) ≤ 2 ^ 54)
    (hcut : relocState (rho off) (cutOf {GP}.facts.ctlK {GP}.facts.scK) = cutOf {GP}.facts.ctlK T)
    (hI : Inv off c input S0 T 0) (hrdx : T.getGD 2 = BitVec.ofInt 64 (c : Int)) (hlow : {Mlow} ≤ c){hreach_t} :
    DoneK off c input S0 T ({GA} + LI * c + XM) := by
  have hc55 : (c : Int) < 36028797018963968 := by
    have : (2 : Nat) ^ 54 = 18014398509481984 := rfl
    omega
  have f0 : Fr rodata prog T 0 T.pc T.zf T.cf [(2, (c : Int))] [] :=
    Fr.start T _ ((cut_fields _ _ _ _ hcut).1.trans (by decide +kernel))
      (by intro p hp; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp; subst hp; exact hrdx)
      hI.ok.1 hI.ok.2.1 hI.ok.2.2
  have f0 := f0.pc_congr (pc' := {G_pc}) ((cut_fields _ _ _ _ hcut).2.2.2.2.2.2.2.1.trans (by decide +kernel))""")
        def on_H_P(out, ind, ch, nm):
            G = gen(nm)
            e = ch.vals[2].lean
            for t in f"""have hx := Fr.cut (rho_ok off) (rho_ok 0) _ {G}.facts.ctl0 _ {G}.facts.sc0
  (PreCut.of_cut _ (rho_ok _) _ _ _ hcut) {ch.cur()} {fixed_of(ch)} (by simp [setVal]) (by decide +kernel) (by decide +kernel) (by fr_eq) (by fr_eq) (by decide +kernel)
rw [rho_add] at hx
obtain ⟨hc', hI', hr'⟩ := body_{nm} off c input S0 _ 0 hx (hI.fr {ch.cur()}) (by omega)
have e2 : (X86.isa.run rodata prog (Gen{nm}.facts.len + GenBb.facts.len) (X86.isa.run rodata prog {ch.i} T)).getGD 2 =
    (X86.isa.run rodata prog {ch.i} T).getGD 2 := by
  rw [← envOf_gdVar _ 2 (by decide), ← envOf_gdVar _ 2 (by decide)]; exact hr'
have hd := afterB off c input S0 hb _ 0 _ (Nat.le_refl _) (by omega) (by simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add] using hc') (by simpa only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one] using hI') (by
  rw [e2, {ch.cur()}.vals (2, {e}) (by simp [setVal])]
  congr 1 <;> (try push_cast) <;> omega){HE_ARG}
rw [len_{nm}, len_Bb] at hd
exact (Done.run rfl (Done.run rfl hd)).mono (by unfold LI XM; omega)""".split('\n'):
                out.append(' ' * ind + t)
        L.extend(emit_dispatch(2, 'f0', '(c : Int)', 0, 'c', Mlow, G_pc, 'off', 0, '0', on_H_P, skip=set(PEXC)))
        L.append('')
    # ------------------------------------------------------------------ the entry
    ENT = entry
    def policy_path(cv):
        ch = FrChain(prog, rodata, 'x', [], 0)
        ch.vals = {CR: Val('c', cv)}; ch.pc = ENT
        pcs = []
        while X.fr_step(prog, rodata, ch.pc, {k: v.py for k, v in ch.vals.items()}, bool(ch.zf), bool(ch.cf)) is not None:
            pcs.append(ch.pc)
            k_, info = ch.step()
            if k_ == 'tail':
                return pcs + ['tail']
        return pcs + [ch.pc]
    bigp = policy_path(BIG)
    assert bigp[-1] == A['P0'], bigp
    Mp = 0
    for cv in range(A['maxc'] + 1):
        if policy_path(cv) != bigp:
            Mp = cv + 1
    PL = max(lens[pv] for pv in p_names)
    SA = GA + PL + 40
    L.append(f"""/-- The step bound of a call on `c` nodes. -/
def steps (off c : Nat) : Nat := {SA} + LI * c + XM

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
/-- **`{SYM(kb)}` on any number of nodes**, from a fresh call. -/
theorem norm_thm : NormThm rodata prog {ENT} steps targets := by
  intro off c input S hE hb hpc
  have I0 : Inv off c input S S 0 := ⟨hE.ok, hE.inp, fun _ _ => rfl, fun n hn => absurd hn (Nat.not_lt_zero _)⟩
  have hc55 : (c : Int) < 36028797018963968 := by
    have : (2 : Nat) ^ 54 = 18014398509481984 := rfl
    omega
  have hmb : {NB} * off ≤ 2 ^ 54 := by omega
  have f0 := ({KNS}.Fr.entry rodata prog off c input S hE).pc_congr (pc' := {ENT}) hpc""")
    def entry_case(ind, cv):
        out = []
        oo = lambda t: out.append(' ' * ind + t)
        vals = {CR: Val('(c : Int)', None, BIG)} if cv == 'sym' else {CR: Val(f'((({cv} : Nat)) : Int)', cv)}
        ch, kind, info = run_chain(out, ind, 'f', vals, ENT, None, None, set())
        if cv == 'sym':
            # the flags at P0 for large counts (decided by `fr_eq` from `Mp ≤ c`)
            ch2 = FrChain(prog, rodata, 'x', [], 0); ch2.vals = {CR: Val('c', BIG)}; ch2.pc = ENT
            while ch2.pc != A['P0']:
                ch2.step()
            flags = (bool(ch2.zf), bool(ch2.cf)) if ch2.i > 0 else (False, False)
        else:
            flags = (bool(ch.zf), bool(ch.cf)) if ch.i > 0 else (False, False)
        f = ch.cur()
        if kind == 'tail':
            cnd, name, hi = info
            sym = name if name.startswith('keccaktree_') else SYM(name)
            oo(f'have hr := {f}.jcct_taken .{cnd} "{sym}" {hi} (by fr_cond)')
            cc = 'c' if cv == 'sym' else str(cv)
            oo(f'rw [show steps off {cc} = ({ch.i} + 1) + (steps off {cc} - ({ch.i} + 1)) by unfold steps; omega, Isa.run_add, hr,')
            oo(f'  Isa.run_halted _ _ _ _ _ rfl]')
            oo(f'refine ⟨rfl, {f}.err, fun q _ => by rw [{f}.near.2.2.2.2.2.2.1], Or.inr ⟨"{sym}", 0, rfl, by decide, by omega,')
            oo(f'  fun n hn => absurd hn (Nat.not_lt_zero _), ?_⟩⟩')
            oo(f'simp only [Nat.add_zero, Nat.sub_zero]')
            oo(f'exact ⟨handover_fr hE {f} (by decide) _ ⟨rfl, rfl, rfl, rfl, {f}.err, rfl, rfl⟩, hb⟩')
            return out
        assert kind == 'exit' and ch.pc == A['P0'], (cv, kind, ch.pc)
        pv = 'P' + ('t' if flags[0] else 'f') + ('t' if flags[1] else 'f')
        assert pv in p_names, (pv, p_names)
        GP = gen(pv)
        zfp = '(by fr_eq)' if ch.i > 0 else '(hE.ctrl.2.2.1.trans (by decide +kernel))'
        cfp = '(by fr_eq)' if ch.i > 0 else '(hE.ctrl.2.2.2.1.trans (by decide +kernel))'
        cc = 'c' if cv == 'sym' else str(cv)
        for t in f"""have hx := Fr.cut (rho_ok off) (rho_ok 0) entryCtl {GP}.facts.ctl0 entrySc {GP}.facts.sc0
  (PreCut.entry off {cc} input S hE hb) {f} {fixed_of(ch)} (by simp [setVal]) (by decide +kernel) (by decide +kernel) {zfp} {cfp} (by decide +kernel)
rw [rho_add, Nat.add_zero] at hx
obtain ⟨ok1, cut1⟩ := {GP}.facts.run (rho off) (rho_ok off) (rho_within off hmb) _ hx (I0.fr {f}).ok
have I1 := (I0.fr {f}).seg {GP}.facts off (by omega) hmb hx (by wok_in) (by wok_out {GP}.facts)
have e2 : (X86.isa.run rodata prog {GP}.facts.len (X86.isa.run rodata prog {ch.i or 0} S)).getGD 2 =
    (X86.isa.run rodata prog {ch.i or 0} S).getGD {CR} := by
  rw [← envOf_gdVar _ 2 (by decide), ← envOf_gdVar _ {CR} (by decide)]
  exact {GP}.facts_rdx _ (rho_ok off) (rho_within off hmb) _ hx (I0.fr {f}).ok
have hd := afterP_{pv} off {cc} input S _ hb cut1 I1 (by
  rw [e2, {f}.vals ({CR}, {vals[CR].lean if cv == 'sym' else f'((({cv} : Nat)) : Int)'}) (by simp [setVal])]
  try rfl) (by omega){' (by omega)' if PEXC else ''}
rw [len_{pv}] at hd
exact (Done.run rfl (Done.run rfl hd)) (steps off {'c' if cv == 'sym' else cv}) (by unfold steps; omega)""".split('\n'):
            oo(t)
        return out
    if Mp == 0:
        L.extend(entry_case(2, 'sym'))
    else:
        cases = ' ∨ '.join([f'c = {cv}' for cv in range(Mp)] + [f'{Mp} ≤ c'])
        L.append(f"  have hcs : {cases} := by omega")
        L.append(f"  rcases hcs with {' | '.join(['rfl'] * Mp + ['hM'])}")
        for cv in list(range(Mp)) + ['sym']:
            L.append("  · -- " + (f"c = {cv}" if cv != 'sym' else f"{Mp} ≤ c"))
            L.extend(entry_case(4, cv))
    L.append('')
    prefix_m = 0
    pc_ = entry
    while True:
        prefix_m += 1
        if X.parse(prog[pc_])[0] in ('test', 'cmpi', 'cmpr'):
            break
        pc_ += 1
    kmov = [j for j, ins in enumerate(prog) if X.parse(ins)[0] == 'kmovw']
    if kmov:
        # AVX-512: the batch subroutine [0, bhi) writes the mask before its masked moves (X86Ann.mkKernelAnn)
        k0 = kmov[0]
        kreg = X.parse(prog[k0])[1][0]
        bhi = next(j for j in range(k0, len(prog)) if X.parse(prog[j])[0] == 'ret') + 1
        assert bhi <= entry, (bhi, entry)
        din = '[' + ', '.join(str(j) for j in range(8) if j != kreg) + ']'
        mk = (f'mkKernelAnn "{SYM(kb)}" {rank} All.targets rodata prog {entry} All.steps {bhi} {k0 + 1} {bhi}\n'
              f'    ({{ Dom1 with k := {din} }} : Dom) (by decide +kernel) All.norm_thm')
        imp = f'import Keccaktree.Asm.{AQ}X86Ann'
    else:
        mk = (f'mkKernel "{SYM(kb)}" {rank} All.targets rodata prog {entry} All.steps {prefix_m} (by decide +kernel) (by decide +kernel)\n'
              f'    (fun _ _ => by unfold All.steps; omega) All.norm_thm')
        imp = f'import Keccaktree.Asm.{AQ}LibX86'
    if WIN:
        imp = f'import Keccaktree.Asm.{AQ}LibWin64'
        if kmov or prefix_m > 1:
            # Win64: `LibWin64.mkKernelAnn` (Asm/X86AnnWin.lean): the first m0 instructions are `prefixOk` set-up
            # instructions (push / mov / sub rsp / and rsp), then `Dom.all` on the rest of the entry prefix (the frame's
            # register saves before the first compare are not `prefixOk` instructions)
            def setup_(ins):
                o_, a_ = X.parse(ins)
                return o_ == 'push' or (o_ == 'mov' and a_[0] != 4) or (o_ in ('sub', 'andi') and a_[0] == 4)
            m0 = 0
            while m0 < prefix_m - 1 and setup_(prog[entry + m0]):
                m0 += 1
            bhi = next(j for j in range(len(prog)) if X.parse(prog[j])[0] == 'ret') + 1
            assert bhi <= entry, (bhi, entry)
            if kmov:
                lo_, hi_, din_ = k0 + 1, bhi, f'({{ Dom1 with k := {din} }} : Dom)'
            else:
                lo_, hi_, din_ = 0, 0, 'Dom1'
            mk = (f'mkKernelAnn "{SYM(kb)}" {rank} All.targets rodata prog {entry} All.steps {bhi} {m0} {entry + prefix_m} {lo_} {hi_}\n'
                  f'    {din_} (by decide +kernel) (by decide +kernel) (by decide) All.norm_thm')
            imp = f'import Keccaktree.Asm.{AQ}X86AnnWin'
    text = '\n'.join(L) + f'\nend Keccaktree.Kernels.{d}.All\n'
    if K320: text = text.replace('absorbNode', 'absorbNode320')   # the absorbed state of an 80-byte node (Asm/K320/Node.lean)
    lib = f"""import Keccaktree.Kernels.{d}.All
{imp}
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
/-! GENERATED by lean/x86_glue.py; do not edit.
# `{SYM(kb)}` as a kernel of the library (any flags/masks at a call or tail call) -/
namespace Keccaktree.Kernels.{d}.Lib
open Keccaktree.Asm Keccaktree.Asm.X86 Keccaktree.Asm.{LNS}
open Keccaktree.Kernels.{d} (prog rodata)

{('set_option maxHeartbeats 0 in' + chr(10) + 'set_option maxRecDepth 100000 in' + chr(10)) if kmov else ('' if kl in LEGACY_LIB and not WIN else 'set_option maxHeartbeats 4000000 in' + chr(10))}def kernel : {AQ}Library.KernelThm X86.isa {ENT_T} Digest :=
  {mk}

end Keccaktree.Kernels.{d}.Lib
"""
    if THRESH:
        text, lib = thresh_transform(text, lib, d, sorted(segs))
        open(os.path.join(OUT or kdir, 'AllV.lean'), 'w').write(text)
        open(os.path.join(OUT or kdir, 'LibV.lean'), 'w').write(lib)
    else:
        open(os.path.join(OUT or kdir, 'Lib.lean'), 'w').write(lib)
        open(os.path.join(OUT or kdir, 'All.lean'), 'w').write(text)
    print('written (exits, body)')


if __name__ == '__main__':
    try:
        main()
    except AssertionError as e:
        if UNREACH or 'no exit for' not in str(e):
            raise
        print('missing exit', e, '-> retry with the unreachable loop-head counts excluded')
        UNREACH = True
        main()
