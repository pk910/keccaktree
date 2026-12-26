#!/usr/bin/env python3
"""Cross-check that lean/Keccaktree/Generic.lean is a literal transcription of
src/keccak256_generic.c and keccak256_1_generic.go.

Both sources are unrolled, lane-complemented keccak-f implementations
(literal rho offsets and pi destinations, chi row by row). The Lean model
transcribes every round statement by statement. This script parses each round
in every source into SSA form (each assignment gets a fresh version, each use
resolves to the latest version) with the operators as trees, and requires the
statement lists to be equal:

  C   KECCAK_ROUND (all 24 rounds)       = Generic.roundC
  Go  round 0 (sparse initial state)     = Generic.round0Go
  Go  loop body, first half  (E -> A)    = Generic.roundGoEA
  Go  loop body, second half (A -> E)    = Generic.roundGoAE
  Go  round 23 (squeezed row only)       = Generic.round23Go

It also checks the RC tables (C, Go, Lean), the round constants written as
literals (C rounds 0 and 23), and the loop shapes that pick RC[r] / RC[r + 1].
"""
import re, sys, pathlib

repo = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else '.')
c_src = (repo / 'src/keccak256_generic.c').read_text()
go_src = (repo / 'keccak256_1_generic.go').read_text()
lean_src = (repo / 'lean/Keccaktree/Generic.lean').read_text()

ok = True
def report(what, same):
    global ok
    ok &= same
    print('%-44s %s' % (what, 'same' if same else 'DIFFER'))

# ---------------------------------------------------------------- tables

def hexes(body):
    return [int(x, 16) for x in re.findall(r'0x([0-9a-fA-F]+)', body)]

def c_table(src, pat):
    m = re.search(pat, src, re.S)
    assert m, pat
    body = src[m.end():]
    return hexes(body[:body.index('}')])

rc_c = c_table(c_src, r'RC\[24\] = \{')
rc_go = c_table(go_src, r'keccakRC = \[24\]uint64\{')
m = re.search(r'def RC \(\w+ : Nat\) : \w+ :=\s*match \w+ with(.*?)\| _', lean_src, re.S)
assert m, 'Lean RC'
pairs = {int(i): int(v, 16) for i, v in re.findall(r'\|\s*(\d+)\s*=>\s*0x([0-9a-fA-F]+)#64', m.group(1))}
rc_lean = [pairs[i] for i in range(24)]
assert len(rc_c) == len(rc_go) == len(rc_lean) == 24
report('RC table: C vs Lean', rc_c == rc_lean)
report('RC table: Go vs Lean', rc_go == rc_lean)

# ---------------------------------------------------------------- expressions

TOK = re.compile(r'\s*(0x[0-9a-fA-F]+(?:#64|ULL)?|\d+|~~~|\^\^\^|\|\|\||&&&|[A-Za-z_][\w.]*(?:\[[^\]]*\])?|[()^|&~,])')

def tokenize(s):
    s = s.strip()
    out, i = [], 0
    while i < len(s):
        m = TOK.match(s, i)
        assert m and m.end() > i, 'cannot tokenize %r at %r' % (s, s[i:])
        out.append(m.group(1))
        i = m.end()
    return out

BIN = {'^': 'xor', '^^^': 'xor', '|': 'or', '|||': 'or', '&': 'and', '&&&': 'and'}

class P:
    """Expression parser for both syntaxes. A chain of binary operators must use
    one operator (the sources parenthesize every mix), so no precedence rules
    (which differ between C, Go and Lean) are needed."""
    def __init__(self, toks, lean, name):
        self.t, self.i, self.lean, self.name = toks, 0, lean, name
    def peek(self):
        return self.t[self.i] if self.i < len(self.t) else None
    def take(self, want=None):
        tok = self.peek()
        assert tok is not None and (want is None or tok == want), (self.name, want, tok, self.t)
        self.i += 1
        return tok
    def expr(self):
        first = self.unary()
        args, op = [first], None
        while self.peek() in BIN:
            o = BIN[self.take()]
            assert op in (None, o), 'unparenthesized operator mix in %s: %s' % (self.name, ' '.join(self.t))
            op = o
            args.append(self.unary())
        return (op, *args) if op else first
    def unary(self):
        tok = self.peek()
        if tok in ('~', '~~~') or (tok == '^' and not self.lean):   # Go's unary ^ is NOT
            self.take()
            return ('not', self.unary())
        return self.atom()
    def atom(self):
        tok = self.take()
        if tok == '(':
            e = self.expr()
            self.take(')')
            return e
        if tok in ('ROL', 'bits.RotateLeft64'):
            if self.lean:                       # ROL x n
                x = self.atom()
                n = self.atom()
            else:                               # ROL(x, n)
                self.take('(')
                x = self.expr()
                self.take(',')
                n = self.expr()
                self.take(')')
            assert n[0] == 'num', (self.name, n)
            return ('rol', x, n[1])
        mh = re.fullmatch(r'0x([0-9a-fA-F]+)(?:#64|ULL)?', tok)
        if mh:
            return ('num', int(mh.group(1), 16))
        if tok.isdigit():
            return ('num', int(tok))
        return ('var', tok)

def ssa(stmts, lean, name, resolve_var):
    """stmts: [(lhs, rhs-text)] in order. Returns [(target, tree)] with versioned names."""
    ver, out, lean_names = {}, [], {}
    def fix(tree):
        if tree[0] == 'var':
            v = tree[1]
            if lean and v in lean_names:
                return ('var', lean_names[v])
            base = resolve_var(v, False)
            if base[0] == 'in':
                return ('in', base[1])
            assert base not in (None,) and base[0] != 'out', '%s: use of %s' % (name, v)
            assert base in ver, '%s: use of %s before definition' % (name, v)
            return ('var', '%s.%d' % (base, ver[base]))
        if tree[0] in ('num',):
            return tree
        if tree[0] == 'rol':
            return ('rol', fix(tree[1]), tree[2])
        return (tree[0], *[fix(a) for a in tree[1:]])
    for lhs, rhs in stmts:
        tree = fix(P(tokenize(rhs), lean, name).expr())
        base = resolve_var(lhs, True)
        assert base is not None, '%s: target %s' % (name, lhs)
        if base[0] == 'out':
            tgt = 'out%d' % base[1]
        else:
            ver[base] = ver.get(base, 0) + 1
            tgt = '%s.%d' % (base, ver[base])
            if lean:
                lean_names[lhs] = tgt
        out.append((tgt, tree))
    return out

# name resolution -------------------------------------------------------

TEMP = re.compile(r'([BCDN])(\d)$')

def c_resolver(inp, outp, rc_name):
    def res(v, is_lhs):
        if v == rc_name:
            return ('in', 'rc')
        m = re.fullmatch(r'%s(\d+)' % inp, v)
        if m:
            assert not is_lhs, 'write to input lane ' + v
            return ('in', int(m.group(1)))
        m = re.fullmatch(r'%s(\d+)' % outp, v)
        if m:
            return ('out', int(m.group(1)))
        m = TEMP.fullmatch(v)
        if m:
            return m.group(1).lower() + m.group(2)
        return None
    return res

LTEMP = re.compile(r'[a-z]([bcdn])(\d)_\d+$')

def lean_resolver(inp, rc_name):
    def res(v, is_lhs):
        if v == rc_name:
            return ('in', 'rc')
        m = re.fullmatch(r'%s\[(\d+)\]' % inp, v)
        if m:
            assert not is_lhs
            return ('in', int(m.group(1)))
        m = re.fullmatch(r'e(\d+)', v)
        if m and is_lhs:
            return ('out', int(m.group(1)))
        m = LTEMP.fullmatch(v)
        if m and is_lhs:
            return m.group(1) + m.group(2)
        return None
    return res

# statement extraction --------------------------------------------------

ASSIGN = re.compile(r'^\s*([A-Za-z_#]\w*(?:##\d+)?)\s*=\s*(.*?);?\s*$')

def c_like_stmts(lines):
    out = []
    for ln in lines:
        ln = ln.split('//')[0].rstrip().rstrip('\\').rstrip()
        ln = re.sub(r'/\*.*?\*/', '', ln)
        ln = ln.replace('##', '')
        ln = ln.strip()
        if not ln or ln.startswith(('do', '}', '#define')):
            continue
        m = ASSIGN.match(ln)
        assert m, 'not an assignment: %r' % ln
        out.append((m.group(1), m.group(2).rstrip(';').strip()))
    return out

def lean_def(name):
    m = re.search(r'^def %s \((\w+) : [^)]*\) \((\w+) : W\) :[^\n]*:=\n(.*?)\n  #v\[([^\]]*)\]' % name, lean_src, re.S | re.M)
    if not m:
        m = re.search(r'^def %s \((\w+) : [^)]*\) :[^\n]*:=\n(.*?)\n  #v\[([^\]]*)\]' % name, lean_src, re.S | re.M)
        assert m, 'Lean def ' + name
        inp, rcn, body, vec = m.group(1), None, m.group(2), m.group(3)
    else:
        inp, rcn, body, vec = m.group(1), m.group(2), m.group(3), m.group(4)
    stmts = []
    for ln in body.split('\n'):
        lm = re.fullmatch(r'\s*let (\w+) := (.*)', ln)
        assert lm, '%s: %r' % (name, ln)
        stmts.append((lm.group(1), lm.group(2)))
    outs = [x.strip() for x in vec.split(',')]
    return inp, rcn, stmts, outs

def compare(label, src_stmts, src_res, lean_name, n_out, rc_tok):
    inp, rcn, lstmts, outs = lean_def(lean_name)
    a = ssa(src_stmts, False, label, src_res)
    b = ssa(lstmts, True, lean_name, lean_resolver(inp, rcn))
    same = a == b and outs == ['e%d' % i for i in range(n_out)]
    written = sorted(int(t[3:]) for t, _ in a if t.startswith('out'))
    same &= written == list(range(n_out))
    if not same:
        for k, (x, y) in enumerate(zip(a, b)):
            if x != y:
                print('  first difference at statement %d:\n    source %s\n    Lean   %s' % (k, x, y))
                break
        else:
            print('  statement counts: source %d, Lean %d' % (len(a), len(b)))
    report('%s = %s' % (label, lean_name), same)

# C: the round macro ------------------------------------------------------
m = re.search(r'#define KECCAK_ROUND\(A, E, rc\)(.*?)\} while \(0\)', c_src, re.S)
assert m, 'KECCAK_ROUND'
c_round = c_like_stmts(m.group(1).split('\n'))
compare('C KECCAK_ROUND', c_round, c_resolver('A', 'E', 'rc'), 'roundC', 25, 'rc')

# C: the node uses RC[0] and RC[23] as literals and RC[r], RC[r + 1] in the loop
# (each node function on its own: keccak256_node, and keccak320_node, which shares the macro)
def c_function(name):
    m = re.search(r'static void %s\(unsigned char \*output, const unsigned char \*input\) \{(.*?)\n\}\n' % name,
                  c_src, re.S)
    assert m, name
    return m.group(1)

want = [('A', 'E', '0x%016xULL' % rc_c[0]), ('E', 'A', 'RC[r]'), ('A', 'E', 'RC[r + 1]'),
        ('E', 'A', '0x%016xULL' % rc_c[23])]
for node in ('keccak256_node', 'keccak320_node'):
    body = c_function(node)
    calls = re.findall(r'KECCAK_ROUND\((\w), (\w), ([^)]*)\);', body)
    report('C %s round sequence' % node,
           [(x, y, z.lower()) for x, y, z in calls] == [(x, y, z.lower()) for x, y, z in want]
           and body.count('for (int r = 1; r < 23; r += 2) {') == 1)
# C keccak320_node: the absorb (A0 .. A24 before round 0) and the stores = Generic320.absorbC320 / nodeC320
def c320_absorb():
    hdr = (repo / 'src/keccak_variant.h').read_text()
    ds = re.search(r'#ifndef KT320_DS\n#define KT320_DS (0x[0-9a-f]+)', hdr).group(1)
    rate = re.search(r'#ifndef KT320_RATE\n#define KT320_RATE (\d+)', hdr).group(1)
    body = c_function('keccak320_node')
    pre = body[:body.index('KECCAK_ROUND')]
    # the preprocessor branch of the configured rate
    m = re.search(r'#if KT320_RATE == 136\n(.*?)#else\n(.*?)#endif\n', pre, re.S)
    pre = pre[:m.start()] + (m.group(1) if rate == '136' else m.group(2)) + pre[m.end():]
    lanes = {}
    for targets, rhs in re.findall(r'^\s*((?:A\d+ = )+)([^;=]+);', pre, re.M):
        rhs = rhs.strip()
        mm = re.match(r'^(~?)ld64\(input(?: \+ (\d+))?\)$', rhs)
        if mm:
            v = '%sld64 input %s' % ('~~~' if mm.group(1) else '', mm.group(2) or '0')
        elif rhs == 'KT320_DS':
            v = '%s#64' % ds
        elif rhs == '0':
            v = '0'
        elif rhs == '~0ULL':
            v = '~~~0#64'
        elif rhs == '0x8000000000000000ULL':
            v = '0x8000000000000000#64'
        else:
            raise SystemExit('keccak320_node: unexpected initialiser ' + rhs)
        for t in re.findall(r'A(\d+)', targets):
            assert int(t) not in lanes, t
            lanes[int(t)] = v
    return [lanes.get(i) for i in range(25)], body, ds, rate

lean320 = (repo / 'lean/Keccaktree/Generic320.lean').read_text()
c_init, c_body320, ds320, rate320 = c320_absorb()
m = re.search(r'def absorbC320 \(input : Nat → BitVec 8\) : Lanes :=\n  #v\[(.*?)\]\n', lean320, re.S)
lean_init = [x.strip() for x in m.group(1).replace('\n', ' ').split(',')]
report('C keccak320_node absorb = absorbC320', c_init == lean_init and ds320 == '0x1f' and rate320 == '136')
c_st = re.findall(r'st64\(output(?: \+ (\d+))?, (~?)A(\d)\);', c_body320)
lean_c320 = lean320[lean320.index('def nodeC320'):lean320.index('def hashC320')]
lean_st = re.findall(r'\| (\d|_) => st64 (\(~~~a\[(\d)\]\)|a\[(\d)\]) \(j.val % 8\)', lean_c320)
report('C keccak320_node stores = nodeC320',
       [(int(o or 0) // 8, bool(n), int(l)) for o, n, l in c_st] == [(i, True, i) if i in (1, 2) else (i, False, i) for i in range(5)]
       and [(k, t.startswith('(~~~'), int(a or b)) for k, t, a, b in lean_st] ==
           [('0', False, 0), ('1', True, 1), ('2', True, 2), ('3', False, 3), ('_', False, 4)]
       and 'let e := roundC a (RC 0)\n  let e := loopC 1 e 11\n  let a := roundC e (RC 23)' in lean_c320
       and 'keccak320_node(output + 40 * k, input + 80 * k)' in c_src)
report('C: no other use of KECCAK_ROUND', len(re.findall(r'KECCAK_ROUND\(', c_src)) == 9)
report('Lean nodeC / loopC round sequence',
       'let e := roundC a (RC 0)\n  let e := loopC 1 e 11\n  let a := roundC e (RC 23)' in lean_src
       and '| k + 1 => loopC (r + 2) (roundC (roundC e (RC r)) (RC (r + 1))) k' in lean_src)

# Go: the four sections -----------------------------------------------------
go_lines = go_src.split('\n')
def go_section(start_pat, stop_pat):
    i = next(k for k, l in enumerate(go_lines) if re.search(start_pat, l))
    j = next(k for k in range(i + 1, len(go_lines)) if re.search(stop_pat, go_lines[k]))
    return [l for l in go_lines[i + 1:j] if l.strip() and not l.strip().startswith('//')]

r0 = c_like_stmts(go_section(r'// round 0 ', r'// rounds 1\.\.22'))
loop = c_like_stmts(go_section(r'for rc := 1; rc < 23; rc \+= 2 \{', r'^\t\t\}$'))
r23 = c_like_stmts(go_section(r'// round 23', r'^\s*d := &digests'))
half = len(loop) // 2
assert loop[half][0] == 'C0' and len(loop) == 2 * half, 'Go loop body halves'

compare('Go round 0', r0, c_resolver('A', 'E', None), 'round0Go', 25, None)
compare('Go loop first half (E->A)', loop[:half], c_resolver('E', 'A', 'keccakRC[rc]'), 'roundGoEA', 25, 'rc')
compare('Go loop second half (A->E)', loop[half:], c_resolver('A', 'E', 'keccakRC[rc+1]'), 'roundGoAE', 25, 'rc')
compare('Go round 23', r23, c_resolver('E', 'A', None), 'round23Go', 5, None)
report('Go round 0 / 23 constants = RC[0] / RC[23]',
       ('0x%016x' % rc_go[0]) in ''.join(r for _, r in r0) and ('0x%016x' % rc_go[23]) in ''.join(r for _, r in r23))
report('Lean nodeGo / loopGo round sequence',
       'let e := round0Go (absorbGo l r)\n  let e := loopGo 1 e 11\n  let a := round23Go e' in lean_src
       and '| k + 1 => loopGo (rc + 2) (roundGoAE (roundGoEA e (RC rc)) (RC (rc + 1))) k' in lean_src
       and 'for rc := 1; rc < 23; rc += 2 {' in go_src)

# Go keccak320_1_generic.go: the same sections as keccak256_1_generic.go, a full round 0, its own absorb
go320 = (repo / 'keccak320_1_generic.go').read_text()
go256_lines = go_lines
go_lines = go320.split('\n')
loop320 = go_section(r'for rc := 1; rc < 23; rc \+= 2 \{', r'^\t\t\}$')
r23_320 = go_section(r'// round 23', r'^\s*d := &digests')
r0_320 = go_section(r'// round 0$', r'// rounds 1\.\.22')
go_lines = go256_lines
loop256 = go_section(r'for rc := 1; rc < 23; rc \+= 2 \{', r'^\t\t\}$')
r23_256 = go_section(r'// round 23', r'^\s*d := &digests')
report('Go keccak320 loop body = Go keccak256 loop body', loop320 == loop256 and len(loop256) == 130)
report('Go keccak320 round 23 = Go keccak256 round 23', r23_320 == r23_256)
report('Go keccak320 round 0 = loop second half with keccakRC[0]',
       [l.strip() for l in r0_320] == [l.strip().replace('keccakRC[rc+1]', 'keccakRC[0]') for l in loop256[len(loop256) // 2:]])
pre320 = go320[go320.index('// absorb'):go320.index('// round 0\n')]
g = {}
for t, neg, src, a in re.findall(r'^\t\t(A\d+) = (\^?)binary\.LittleEndian\.Uint64\(([lr])\[(\d+):\d+\]\)$', pre320, re.M):
    g[int(t[1:])] = '%sld64 %s %s' % ('~~~' if neg else '', src, a)
consts = dict(re.findall(r'^const (Keccak320\w+) = (\w+)$', go320, re.M))
go_ok = consts.get('Keccak320Domain') == '0x1f' and consts.get('Keccak320Rate') == '136'
go_ok &= 'A10 = Keccak320Domain\n\t\tA12, A17, A20 = ^uint64(0), ^uint64(0), ^uint64(0)\n\t\tif keccak320PadLane == 16 {\n\t\t\tA16 = 0x8000000000000000\n' in pre320
go_ok &= 'const keccak320PadLane = Keccak320Rate/8 - 1' in go320
g.update({10: '0x1f#64', 12: '~~~0#64', 17: '~~~0#64', 20: '~~~0#64', 16: '0x8000000000000000#64'})
# every assignment before round 0 is one of the forms above (the remaining lanes are zero by declaration)
n_assign = len(re.findall(r'^\t\t\t?A\d+(?:, A\d+)* = ', pre320, re.M))
go_ok &= n_assign == 10 + 1 + 1 + 2
m = re.search(r'def absorbGo320 \(l r : Nat → BitVec 8\) : Lanes :=\n  #v\[(.*?)\]\n', lean320, re.S)
report('Go keccak320 absorb = absorbGo320',
       go_ok and [g.get(i, '0') for i in range(25)] == [x.strip() for x in m.group(1).replace('\n', ' ').split(',')])
st = re.findall(r'binary\.LittleEndian\.PutUint64\(d\[(\d+):\d+\], (\^?)A(\d)\)', go320)
report('Go keccak320 stores / nodeGo320 round sequence',
       [(int(o) // 8, bool(n), int(l)) for o, n, l in st] == [(i, i in (1, 2), i) for i in range(5)]
       and 'let e := roundGoAE (absorbGo320 l r) (RC 0)\n  let e := loopGo 1 e 11\n  let a := round23Go e' in lean320)

print('ALL ROUNDS AND TABLES MATCH' if ok else 'MISMATCH')
sys.exit(0 if ok else 1)
