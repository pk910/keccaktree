import Keccaktree.Asm.Arm
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
/-!
# RISC-V kernel semantics

The instruction subset of `src/keccak256_{rv64_x1,zbb_x1,rvv,rvv_zvkb}.S` on
the shared machine state, and of their keccak320 twins (`keccak320_<k>.o`).  The general registers `x0..x31` are data words in
`gd` (`x0` reads as zero; pointers and counts are constants in the `gprWord`
encoding, decoded by `Arm.gx`); the vector registers `v0..v31` hold
`vlmax = VLEN/64` lanes (`vlmax ≤ 8`), of which the first `vl` are active.
Vector operations leave the tail lanes undisturbed (one of the behaviours
`ta` allows; the tail never feeds an active lane).  The vector configurations
are `e64, m1` (`vsetvli`) and, for the byte copies of misaligned buffers,
`e8, m4/m8` (`vsetvlie8`: `vl` counts bytes, read by `vle8`/`vse8` only; the
translator checks that no `e64` operation runs under an `e8` setting).

**Strided segments** (keccak320: 80-byte nodes, 40-byte digests).  `vlsseg<nf>e64.v` / `vssseg<nf>e64.v`
take the byte stride from a general register; the model needs it to be a known non-negative multiple
of 8 (whole words) and moves field `f` of segment `l < vl` between register `d + f`, lane `l`, and the
word `stride/8 · l + f` after the base (see `exec`).

**`vsetvli … e8` beyond `VLMAX`.**  `vsetvlie8` sets `vl = min(avl, VLMAX)` with `VLMAX = lmul·VLEN/8`
bytes.  For `avl ≤ VLMAX` that is the only legal value; for `VLMAX < avl < 2·VLMAX` RVV 1.0 §6.3 also
allows any `vl ≥ ⌈avl/2⌉`, which the model does not cover (the keccak256 kernels never ask for more
than `VLMAX`; the keccak320 RVV twins do, in the byte copy of a misaligned input: `80·vl` bytes at
`e8, m8`, where `VLMAX` is `VLEN` bytes, i.e. 64 bytes per `e64` lane).  `Riscv.isaCh` models the hardware's choice at the `e64` `vsetvli` only.

**Bytes.**  Memory is word-addressed per region; a byte address `⟨r, o⟩` is byte
`o % 8` of word `o / 8` (little endian).  `lbu`/`sb` read / insert one byte;
`vle8`/`vse8` move `vl` bytes (a whole number of words) between memory and a
register group (word `j` ↔ register `d + j / vlmax`, lane `j % vlmax`); at a
misaligned address each word is assembled from / split into the two memory
words it straddles (`joinWords`, `splitWords`).
-/
namespace Keccaktree.Asm.Riscv
open Keccaktree.Asm
open Keccaktree.Asm.X86 hiding gx setX withX next
open Keccaktree.Asm.Arm (gx setX withX addr withAddr)
open LaneOps

inductive Op2 where
  | xor | or | and | add | sub | andn
  deriving Repr, DecidableEq
inductive OpI where
  | xori | ori | andi | addi | slli | srli | rori
  deriving Repr, DecidableEq
inductive VOp where
  | xor | and | or | andn
  deriving Repr, DecidableEq
inductive VSh where
  | sll | srl | ror
  deriving Repr, DecidableEq
inductive BCond where
  | eq | ne | geu
  deriving Repr, DecidableEq

inductive Instr where
  -- scalar
  | op (d a b : Nat) (k : Op2)
  | opi (d a : Nat) (k : OpI) (imm : BitVec 64)
  | li (d : Nat) (imm : BitVec 64)
  | mv (d a : Nat)
  | not (d a : Nat)
  | lea (d : Nat) (a : Addr)                -- `auipc` resolved to the constant table
  | ld (d base : Nat) (off : Int)
  | sd (src base : Nat) (off : Int)
  | br (c : BCond) (a b : Nat) (target : Nat)
  | j (target : Nat)
  | ret
  | nop
  | unsupported (name : String)
  -- vector (`e64, m1`)
  | vsetvli (d a : Nat)
  | vop (d a b : Nat) (k : VOp)
  | vnot (d a : Nat)
  | vshifti (d a : Nat) (k : VSh) (imm : Nat)
  | vshiftx (d a : Nat) (k : VSh) (x : Nat)
  | vxorx (d a x : Nat)
  | vmvi (d : Nat) (imm : BitVec 64)
  | vmvx (d x : Nat)
  | vmvv (d a : Nat)
  | vlseg (d base nf : Nat)
  | vsseg (src base nf : Nat)
  -- bytes (the copies of misaligned buffers)
  | lbu (d base : Nat) (off : Int)
  | sb (src base : Nat) (off : Int)
  | vsetvlie8 (d a lmul : Nat)                -- `vsetvli d, a, e8, m<lmul>`: `vl` in bytes
  | vle8 (d base : Nat)
  | vse8 (src base : Nat)
  -- strided segments (`e64, m1`; the keccak320 twins): the byte stride is general register `x`
  | vlsseg (d base nf x : Nat)                -- `vlsseg<nf>e64.v v<d>, (base), x`
  | vssseg (src base nf x : Nat)              -- `vssseg<nf>e64.v v<src>, (base), x`
  deriving Repr, DecidableEq

variable {α : Type} [LaneOps α]

/-- Read a general register (`x0` is zero). -/
def getR (s : State α) (n : Nat) : α := if n = 0 then const 0 else s.getGD n
/-- Write a general register (writes to `x0` are dropped). -/
def setR (s : State α) (n : Nat) (x : α) : State α := if n = 0 then s else s.setGD n x

def rotr (x : α) (n : Nat) : α := rol x ((64 - n % 64) % 64)
def sub (a b : α) : α := add a (add (not b) (const 1))

def op2 : Op2 → α → α → α
  | .xor, a, b => xor a b
  | .or, a, b => or a b
  | .and, a, b => and a b
  | .add, a, b => add a b
  | .sub, a, b => sub a b
  | .andn, a, b => and a (not b)

def opi : OpI → α → BitVec 64 → α
  | .xori, a, i => xor a (const i)
  | .ori, a, i => or a (const i)
  | .andi, a, i => and a (const i)
  | .addi, a, i => add a (const i)
  | .slli, a, i => shl a i.toNat
  | .srli, a, i => shr a i.toNat
  | .rori, a, i => rotr a i.toNat

def vop : VOp → α → α → α
  | .xor, a, b => xor a b
  | .and, a, b => and a b
  | .or, a, b => or a b
  | .andn, a, b => and a (not b)

/-- Vector shifts: the count's low 6 bits (`SEW = 64`), like the hardware. -/
def vsh : VSh → α → Nat → α
  | .sll, a, n => shl a (n % 64)
  | .srl, a, n => shr a (n % 64)
  | .ror, a, n => rotr a n

/-- Lane `l` of vector register `n`. -/
def lane (s : State α) (n l : Nat) : α := (s.getV n).getD l (const 0)

/-- Write the active lanes of a vector register from a lane function; the tail stays. -/
def setActive (s : State α) (d : Nat) (f : Nat → α) : State α :=
  s.setV d (Vector.ofFn fun i : Fin 8 => if i.val < s.vl then f i.val else lane s d i.val)

def next (s : State α) : State α := { s with pc := s.pc + 1 }

/-- Lanes `l < cnt` of vector register `d` from a lane function; the others stay. -/
def setLanes (s : State α) (d cnt : Nat) (f : Nat → α) : State α :=
  s.setV d (Vector.ofFn fun i : Fin 8 => if i.val < cnt then f i.val else lane s d i.val)

/-! ### Bytes -/

/-- The aligned word holding the byte at `a`. -/
def wordOf (a : Addr) : Addr := ⟨a.region, a.off - a.off % 8⟩
/-- The position of the byte at `a` in its word. -/
def byteOf (a : Addr) : Nat := (a.off % 8).toNat

/-- `w` with byte `k` replaced by the low byte of `x` (`sb`). -/
def insByte (w x : α) (k : Nat) : α :=
  or (and w (const (~~~ (0xff#64 <<< (8 * k))))) (shl (and x (const 0xff#64)) (8 * k))

/-- The `n` words at byte offset `k` (`0 < k < 8`) of the words `ws` (`n + 1` of them). -/
def joinWords (k : Nat) (ws : List α) (n : Nat) : List α :=
  (List.range n).map fun j => or (shr (ws.getD j (const 0)) (8 * k)) (shl (ws.getD (j + 1) (const 0)) (64 - 8 * k))

/-- The `n + 1` words after storing the `n` words `vs` at byte offset `k` (`0 < k < 8`) of them,
whose first word was `lo` and last word `hi`. -/
def splitWords (k : Nat) (lo hi : α) (vs : List α) (n : Nat) : List α :=
  (List.range (n + 1)).map fun j =>
    or (if j = 0 then and lo (const (BitVec.allOnes 64 >>> (64 - 8 * k))) else shr (vs.getD (j - 1) (const 0)) (64 - 8 * k))
      (if j = n then and hi (const (~~~ (BitVec.allOnes 64 >>> (64 - 8 * k)))) else shl (vs.getD j (const 0)) (8 * k))

/-- The `n` words of a byte vector load at `a`. -/
def loadBytes (rodata : Array (BitVec 64)) (s : State α) (a : Addr) (n : Nat) : Option (List α) :=
  if byteOf a = 0 then s.loadWords rodata a n
  else (s.loadWords rodata (wordOf a) (n + 1)).map fun ws => joinWords (byteOf a) ws n

/-- Store the `n ≥ 1` words `vs` of a byte vector store at `a`. -/
def storeBytes (rodata : Array (BitVec 64)) (s : State α) (a : Addr) (vs : List α) (n : Nat) : Option (State α) :=
  if byteOf a = 0 then s.storeWords a vs
  else match s.loadWords rodata (wordOf a) 1, s.loadWords rodata ⟨a.region, (wordOf a).off + 8 * n⟩ 1 with
    | some [lo], some [hi] => s.storeWords (wordOf a) (splitWords (byteOf a) lo hi vs n)
    | _, _ => none

/-- Write the words `ws` (`n` of them) into the register group at `d`: word `j` to register
`d + j / vlmax`, lane `j % vlmax`. -/
def setGroup (vlmax : Nat) (s : State α) (d : Nat) (ws : List α) (n : Nat) : State α :=
  (List.range ((n + vlmax - 1) / vlmax)).foldl
    (fun s' r => setLanes s' (d + r) (min vlmax (n - r * vlmax)) fun l => ws.getD (r * vlmax + l) (const 0)) s

/-- Word `j` of the register group at `src`. -/
def groupWord (vlmax : Nat) (s : State α) (src j : Nat) : α := lane s (src + j / vlmax) (j % vlmax)

/-- The words a strided segment store (`nf` fields per segment, segments `sw ≥ nf` words apart) writes
back over the `n` words `ws` of its span: word `q` is field `q % sw` of segment `q / sw` (register
`src + q % sw`, lane `q / sw`) if `q % sw < nf`, and stays `ws[q]` between the segments. -/
def strideWords (s : State α) (src nf sw n : Nat) (ws : List α) : List α :=
  (List.range n).map fun q => if q % sw < nf then lane s (src + q % sw) (q / sw) else ws.getD q (const 0)

@[simp] theorem strideWords_length (s : State α) (src nf sw n : Nat) (ws : List α) :
    (strideWords s src nf sw n ws).length = n := by simp [strideWords]

/-- Branch condition on two offsets of the same region (counts, or pointers
into the same region; both non-negative on the machine). -/
def brHolds : BCond → Int → Int → Bool
  | .eq, x, y => x == y
  | .ne, x, y => x != y
  | .geu, x, y => y ≤ x

def exec (vlmax : Nat) (rodata : Array (BitVec 64)) (i : Instr) (s : State α) : State α :=
  if s.halted then s else
  match i with
  | .op d a b k => next (setR s d (op2 k (getR s a) (getR s b)))
  | .opi d a k imm => next (setR s d (opi k (getR s a) imm))
  | .li d imm => next (setR s d (const imm))
  | .mv d a => next (setR s d (getR s a))
  | .not d a => next (setR s d (not (getR s a)))
  | .lea d a => if a.region = rRodata then next (setX s d a) else s.fail   -- `auipc` into the constants
  | .ld d base off => withAddr s base off fun a =>
    match s.loadWords rodata a 1 with
    | some [w] => next (setR s d w)
    | _ => s.fail
  | .sd src base off => withAddr s base off fun a =>
    match s.storeWords a [getR s src] with
    | some s' => next s'
    | none => s.fail
  | .br c a b t =>
    match asAddr (getR s a), asAddr (getR s b) with
    | some x, some y => if x.region = y.region then { s with pc := if brHolds c x.off y.off then t else s.pc + 1 } else s.fail
    | _, _ => s.fail
  | .j t => { s with pc := t }
  | .ret => { s with halted := true }
  | .nop => next s
  | .unsupported _ => s.fail
  | .vsetvli d a =>
    match asConst (getR s a) with
    | some avl =>
      let vl := min avl.toNat vlmax
      next { setR s d (const (BitVec.ofNat 64 vl)) with vl := vl }
    | none => s.fail
  | .vop d a b k => next (setActive s d fun l => vop k (lane s a l) (lane s b l))
  | .vnot d a => next (setActive s d fun l => not (lane s a l))
  | .vshifti d a k imm => next (setActive s d fun l => vsh k (lane s a l) imm)
  | .vshiftx d a k x =>
    match asConst (getR s x) with
    | some n => next (setActive s d fun l => vsh k (lane s a l) n.toNat)
    | none => s.fail
  | .vxorx d a x => next (setActive s d fun l => xor (lane s a l) (getR s x))
  | .vmvi d imm => next (setActive s d fun _ => const imm)
  | .vmvx d x => next (setActive s d fun _ => getR s x)
  | .vmvv d a => next (setActive s d fun l => lane s a l)
  | .vlseg d base nf => withAddr s base 0 fun a =>
    match s.loadWords rodata a (nf * s.vl) with
    | some ws =>
      let s' := (List.range nf).foldl (fun s' f => setActive s' (d + f) fun l => ws.getD (nf * l + f) (const 0)) s
      next s'
    | none => s.fail
  | .vsseg src base nf => withAddr s base 0 fun a =>
    let ws := (List.range (nf * s.vl)).map fun q => lane s (src + q % nf) (q / nf)
    match s.storeWords a ws with
    | some s' => next s'
    | none => s.fail
  | .lbu d base off => withAddr s base off fun a =>
    match s.loadWords rodata (wordOf a) 1 with
    | some [w] => next (setR s d (and (shr w (8 * byteOf a)) (const 0xff#64)))
    | _ => s.fail
  | .sb src base off => withAddr s base off fun a =>
    match s.loadWords rodata (wordOf a) 1 with
    | some [w] =>
      match s.storeWords (wordOf a) [insByte w (getR s src) (byteOf a)] with
      | some s' => next s'
      | none => s.fail
    | _ => s.fail
  | .vsetvlie8 d a lmul =>
    match asConst (getR s a) with
    | some avl =>
      -- RVV 1.0 §6.3: `vl = AVL` if `AVL ≤ VLMAX` (`VLMAX = lmul · VLEN / 8` bytes); above that the model
      -- takes `VLMAX`, the choice of the deterministic model (as `vsetvli`; see the header)
      let vl := min avl.toNat (8 * vlmax * lmul)
      next { setR s d (const (BitVec.ofNat 64 vl)) with vl := vl }
    | none => s.fail
  | .vle8 d base => withAddr s base 0 fun a =>
    if s.vl % 8 = 0 ∧ 0 < vlmax then
      match loadBytes rodata s a (s.vl / 8) with
      | some ws => next (setGroup vlmax s d ws (s.vl / 8))
      | none => s.fail
    else s.fail
  | .vse8 src base => withAddr s base 0 fun a =>
    if s.vl % 8 = 0 ∧ 0 < vlmax then
      if s.vl = 0 then next s else
      match storeBytes rodata s a ((List.range (s.vl / 8)).map fun j => groupWord vlmax s src j) (s.vl / 8) with
      | some s' => next s'
      | none => s.fail
    else s.fail
  -- RVV 1.0 §7.5 (strided: element `l` at `x[rs1] + l · x[rs2]`, the stride in bytes) and §7.8.2
  -- (strided segment: field `f` of segment `l < vl` is element `l` of register `vd + f`, at byte
  -- `x[rs1] + l · x[rs2] + 8·f` for `EEW = 64`).  The model takes a stride that is a known
  -- non-negative multiple of 8, `8·sw`, so that field `f` of segment `l` is word `sw · l + f` after
  -- the base, and loads the whole span of `sw · (vl - 1) + nf` words (it fails unless the base is
  -- word-aligned; the words between segments are read but not used).
  | .vlsseg d base nf x => withAddr s base 0 fun a =>
    match asConst (getR s x) with
    | some st =>
      if st.toNat % 8 = 0 ∧ st.toNat < 2 ^ 63 then
        match s.loadWords rodata a (st.toNat / 8 * (s.vl - 1) + nf) with
        | some ws =>
          let s' := (List.range nf).foldl (fun s' f => setActive s' (d + f) fun l => ws.getD (st.toNat / 8 * l + f) (const 0)) s
          next s'
        | none => s.fail
      else s.fail
    | none => s.fail
  -- The strided segment store (§7.8.2).  Segments must not overlap (`nf ≤ sw`: the order of
  -- overlapping accesses is not specified, §7.8).  The span of `sw · (vl - 1) + nf` words is loaded
  -- and stored back with the field words replaced: the words between segments keep their values
  -- (the hardware does not touch them; the model needs them readable and writable).  `vl = 0`
  -- stores nothing.
  | .vssseg src base nf x => withAddr s base 0 fun a =>
    match asConst (getR s x) with
    | some st =>
      if st.toNat % 8 = 0 ∧ st.toNat < 2 ^ 63 ∧ nf ≤ st.toNat / 8 then
        if s.vl = 0 then next s else
        match s.loadWords rodata a (st.toNat / 8 * (s.vl - 1) + nf) with
        | some ws =>
          match s.storeWords a (strideWords s src nf (st.toNat / 8) (st.toNat / 8 * (s.vl - 1) + nf) ws) with
          | some s' => next s'
          | none => s.fail
        | none => s.fail
      else s.fail
    | none => s.fail

def step (vlmax : Nat) (rodata : Array (BitVec 64)) (prog : Array Instr) (s : State α) : State α :=
  exec vlmax rodata (prog.getD s.pc .nop) s

def run (vlmax : Nat) (rodata : Array (BitVec 64)) (prog : Array Instr) : Nat → State α → State α × List Instr
  | 0, s => (s, [])
  | n + 1, s =>
    if s.halted then (s, []) else
    let i := prog.getD s.pc .nop
    let (s', tr) := run vlmax rodata prog n (exec vlmax rodata i s)
    (s', i :: tr)

def execTrace (vlmax : Nat) (rodata : Array (BitVec 64)) (l : List Instr) (s : State α) : State α :=
  l.foldl (fun s i => exec vlmax rodata i s) s

/-! ## Executable harness -/

/-- The state at entry of `name(output, input, count)` (RISC-V ABI): `a0`, `a1`, `a2`, `sp = x2`. -/
def initState (input : Int → α) (zero : α) (count : Nat) (entry : Nat) : State α :=
  let g := ((((Vector.replicate 32 (⟨0, 0⟩ : Addr)).set 10 ⟨rOutput, 0⟩).set 11 ⟨rInput, 0⟩).set 12 ⟨0, count⟩).set 2 ⟨rStack, 1 <<< 20⟩
  { v := Vector.replicate 32 (Vector.replicate 8 (const 0#64))
    g := Vector.replicate 32 ⟨0, 0⟩, gd := Vector.ofFn fun n : Fin 32 => ptr g[n]
    k := Vector.replicate 8 0
    zf := false, cf := false, nf := false, vf := false, vl := 0
    mem := initMem input zero
    pc := entry, depth := 0, err := false, halted := false, tail := none }

/-- Run the kernel on `count` nodes of the test message; `(ok, err, instructions)`. -/
def check (vlmax : Nat) (prog : Array Instr) (rodata : Array (BitVec 64)) (entry : Nat) (count : Nat) :
    Bool × Bool × Nat :=
  let s0 : State (BitVec 64) := initState seqWord 0 count entry
  let (s, tr) := run vlmax rodata prog 400000 s0
  let outs := (List.range (4 * count)).map fun (q : Nat) => s.mem rOutput (Int.ofNat q)
  let exp := (List.range (4 * count)).map fun q => expectWord (q / 4) (q % 4)
  (outs == exp, s.err, tr.length)

end Keccaktree.Asm.Riscv
