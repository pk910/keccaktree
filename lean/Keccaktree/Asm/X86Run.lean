import Keccaktree.Asm.X86Frame
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
/-!
# Steps on concrete states (x86)

The effect of single instructions on a concrete state (`State (BitVec 64)`) whose relevant
registers are known words: what a proof that follows a short straight-line program by hand needs
(the per-core dispatcher `avx2_hybrid`, whose table index is a data value, cannot be run by the
symbolic executor).  Additive: nothing here is imported by the generated proofs.
-/
namespace Keccaktree.Asm.X86
open Keccaktree.Asm

/-- A word with a zero top byte is a plain number. -/
theorem wordGpr_num (v : BitVec 64) (h : v >>> 56 = 0#64) : wordGpr v = ⟨0, (v.toNat : Int)⟩ := by
  have h1 : v.toNat < 2 ^ 56 := by
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.zero_mod, Nat.shiftRight_eq_div_pow] at this
    omega
  unfold wordGpr
  simp only [h, BitVec.toNat_ofNat, Nat.zero_mod, ↓reduceIte]
  congr 1
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega

theorem gx_numw (T : State (BitVec 64)) (n : Nat) (v : BitVec 64) (h : T.getGD n = v) (hv : v >>> 56 = 0#64) :
    gx T n = some ⟨0, (v.toNat : Int)⟩ := by
  simp only [gx, h]
  show some (wordGpr v) = _
  rw [wordGpr_num v hv]

theorem and_ff_num (w : BitVec 64) : (w &&& 0xff#64) >>> 56 = 0#64 := by bv_decide
theorem and_lo32_num (w : BitVec 64) : (w &&& 0xffffffff#64) >>> 56 = 0#64 := by bv_decide
theorem num_of_lt (x : BitVec 64) (h : x.toNat < 256) : x >>> 56 = 0#64 := by
  have h' : x < 256#64 := by rw [BitVec.lt_def]; simpa using h
  bv_decide

theorem and_ff_lt (w : BitVec 64) : (w &&& 0xff#64).toNat < 256 := by
  have : (w &&& 0xff#64) < 256#64 := by bv_decide
  simpa [BitVec.lt_def] using this

/-! ## State updates and their projections (all by `rfl`) -/

def setMem (T : State (BitVec 64)) (m : Region → Int → BitVec 64) : State (BitVec 64) := { T with mem := m }
def setZC (T : State (BitVec 64)) (z c : Bool) : State (BitVec 64) := { T with zf := z, cf := c }
def haltT (T : State (BitVec 64)) (name : String) : State (BitVec 64) := { T with halted := true, tail := some name }
def setPc (T : State (BitVec 64)) (p : Nat) : State (BitVec 64) := { T with pc := p }

section
variable (T : State (BitVec 64))

theorem pj_next_pc : (next T).pc = T.pc + 1 := rfl
theorem pj_next_halted : (next T).halted = T.halted := rfl
theorem pj_next_err : (next T).err = T.err := rfl
theorem pj_next_depth : (next T).depth = T.depth := rfl
theorem pj_next_tail : (next T).tail = T.tail := rfl
theorem pj_next_zf : (next T).zf = T.zf := rfl
theorem pj_next_cf : (next T).cf = T.cf := rfl
theorem pj_next_mem : (next T).mem = T.mem := rfl
theorem pj_next_g : (next T).g = T.g := rfl
theorem pj_next_getGD (k : Nat) : (next T).getGD k = T.getGD k := rfl
theorem pj_setGD_pc (n : Nat) (x : BitVec 64) : (T.setGD n x).pc = T.pc := rfl
theorem pj_setGD_halted (n : Nat) (x : BitVec 64) : (T.setGD n x).halted = T.halted := rfl
theorem pj_setGD_err (n : Nat) (x : BitVec 64) : (T.setGD n x).err = T.err := rfl
theorem pj_setGD_depth (n : Nat) (x : BitVec 64) : (T.setGD n x).depth = T.depth := rfl
theorem pj_setGD_tail (n : Nat) (x : BitVec 64) : (T.setGD n x).tail = T.tail := rfl
theorem pj_setGD_zf (n : Nat) (x : BitVec 64) : (T.setGD n x).zf = T.zf := rfl
theorem pj_setGD_cf (n : Nat) (x : BitVec 64) : (T.setGD n x).cf = T.cf := rfl
theorem pj_setGD_mem (n : Nat) (x : BitVec 64) : (T.setGD n x).mem = T.mem := rfl
theorem pj_setGD_g (n : Nat) (x : BitVec 64) : (T.setGD n x).g = T.g.setIfInBounds n ⟨0, 0⟩ := rfl
theorem pj_setMem_pc (m : Region → Int → BitVec 64) : (setMem T m).pc = T.pc := rfl
theorem pj_setMem_halted (m : Region → Int → BitVec 64) : (setMem T m).halted = T.halted := rfl
theorem pj_setMem_err (m : Region → Int → BitVec 64) : (setMem T m).err = T.err := rfl
theorem pj_setMem_depth (m : Region → Int → BitVec 64) : (setMem T m).depth = T.depth := rfl
theorem pj_setMem_tail (m : Region → Int → BitVec 64) : (setMem T m).tail = T.tail := rfl
theorem pj_setMem_zf (m : Region → Int → BitVec 64) : (setMem T m).zf = T.zf := rfl
theorem pj_setMem_cf (m : Region → Int → BitVec 64) : (setMem T m).cf = T.cf := rfl
theorem pj_setMem_mem (m : Region → Int → BitVec 64) : (setMem T m).mem = m := rfl
theorem pj_setMem_g (m : Region → Int → BitVec 64) : (setMem T m).g = T.g := rfl
theorem pj_setMem_getGD (m : Region → Int → BitVec 64) (k : Nat) : (setMem T m).getGD k = T.getGD k := rfl
theorem pj_setZC_pc (z c : Bool) : (setZC T z c).pc = T.pc := rfl
theorem pj_setZC_halted (z c : Bool) : (setZC T z c).halted = T.halted := rfl
theorem pj_setZC_err (z c : Bool) : (setZC T z c).err = T.err := rfl
theorem pj_setZC_depth (z c : Bool) : (setZC T z c).depth = T.depth := rfl
theorem pj_setZC_tail (z c : Bool) : (setZC T z c).tail = T.tail := rfl
theorem pj_setZC_zf (z c : Bool) : (setZC T z c).zf = z := rfl
theorem pj_setZC_cf (z c : Bool) : (setZC T z c).cf = c := rfl
theorem pj_setZC_mem (z c : Bool) : (setZC T z c).mem = T.mem := rfl
theorem pj_setZC_g (z c : Bool) : (setZC T z c).g = T.g := rfl
theorem pj_setZC_getGD (z c : Bool) (k : Nat) : (setZC T z c).getGD k = T.getGD k := rfl
theorem pj_haltT_pc (name : String) : (haltT T name).pc = T.pc := rfl
theorem pj_haltT_halted (name : String) : (haltT T name).halted = true := rfl
theorem pj_haltT_err (name : String) : (haltT T name).err = T.err := rfl
theorem pj_haltT_depth (name : String) : (haltT T name).depth = T.depth := rfl
theorem pj_haltT_tail (name : String) : (haltT T name).tail = some name := rfl
theorem pj_haltT_zf (name : String) : (haltT T name).zf = T.zf := rfl
theorem pj_haltT_cf (name : String) : (haltT T name).cf = T.cf := rfl
theorem pj_haltT_mem (name : String) : (haltT T name).mem = T.mem := rfl
theorem pj_haltT_g (name : String) : (haltT T name).g = T.g := rfl
theorem pj_haltT_getGD (name : String) (k : Nat) : (haltT T name).getGD k = T.getGD k := rfl
theorem pj_setPc_pc (p : Nat) : (setPc T p).pc = p := rfl
theorem pj_setPc_halted (p : Nat) : (setPc T p).halted = T.halted := rfl
theorem pj_setPc_err (p : Nat) : (setPc T p).err = T.err := rfl
theorem pj_setPc_depth (p : Nat) : (setPc T p).depth = T.depth := rfl
theorem pj_setPc_tail (p : Nat) : (setPc T p).tail = T.tail := rfl
theorem pj_setPc_zf (p : Nat) : (setPc T p).zf = T.zf := rfl
theorem pj_setPc_cf (p : Nat) : (setPc T p).cf = T.cf := rfl
theorem pj_setPc_mem (p : Nat) : (setPc T p).mem = T.mem := rfl
theorem pj_setPc_g (p : Nat) : (setPc T p).g = T.g := rfl
theorem pj_setPc_getGD (p : Nat) (k : Nat) : (setPc T p).getGD k = T.getGD k := rfl
theorem pj_setGD_getGD (n k : Nat) (x : BitVec 64) (hn : n < 32) : (T.setGD n x).getGD k = if k = n then x else T.getGD k :=
  getGD_setGD T n k x hn
theorem pj_run_zero (rodata : Array (BitVec 64)) (prog : Array Instr) : X86.isa.run rodata prog 0 T = T := rfl
end

/-- Projections of updated states: `pj [h₁, …]` simplifies with the projection lemmas and the given facts, then
tries `rfl` / `decide`. -/
syntax "pj" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| pj [$ts,*]) => `(tactic| (
      (try simp only [Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceMod, Nat.reduceMul, Int.reduceAdd, Int.reduceSub,
        Int.reduceDiv, Int.reduceMod, Int.reduceMul, Int.reduceNeg, Bool.false_eq_true, Bool.true_eq_false, ne_eq, not_false_eq_true,
        not_true_eq_false, pj_next_pc, pj_next_halted, pj_next_err, pj_next_depth, pj_next_tail, pj_next_zf, pj_next_cf, pj_next_mem, pj_next_g, pj_next_getGD, pj_setGD_pc, pj_setGD_halted, pj_setGD_err, pj_setGD_depth, pj_setGD_tail, pj_setGD_zf, pj_setGD_cf, pj_setGD_mem, pj_setGD_g, pj_setMem_pc, pj_setMem_halted, pj_setMem_err, pj_setMem_depth, pj_setMem_tail, pj_setMem_zf, pj_setMem_cf, pj_setMem_mem, pj_setMem_g, pj_setMem_getGD, pj_setZC_pc, pj_setZC_halted, pj_setZC_err, pj_setZC_depth, pj_setZC_tail, pj_setZC_zf, pj_setZC_cf, pj_setZC_mem, pj_setZC_g, pj_setZC_getGD, pj_haltT_pc, pj_haltT_halted, pj_haltT_err, pj_haltT_depth, pj_haltT_tail, pj_haltT_zf, pj_haltT_cf, pj_haltT_mem, pj_haltT_g, pj_haltT_getGD, pj_setPc_pc, pj_setPc_halted, pj_setPc_err, pj_setPc_depth, pj_setPc_tail, pj_setPc_zf, pj_setPc_cf, pj_setPc_mem, pj_setPc_g, pj_setPc_getGD, pj_setGD_getGD, pj_run_zero, replicate_setIfInBounds, condHolds,
        Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.or_true, Bool.or_false,
        ↓reduceIte, decide_true, decide_false, $ts,*])
      (try first | done | (with_reducible assumption) | (with_reducible rfl))))

/-- The same, closing with `rfl` at default transparency (the instruction at a known index). -/
syntax "pi" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| pi [$ts,*]) => `(tactic| (
      (try simp only [Nat.reduceAdd, Nat.reduceLT, Nat.reduceEqDiff, Nat.reduceMod, Nat.reduceMul, Int.reduceAdd, Int.reduceSub,
        Int.reduceDiv, Int.reduceMod, Int.reduceMul, Int.reduceNeg, Bool.false_eq_true, Bool.true_eq_false, ne_eq, not_false_eq_true,
        not_true_eq_false, pj_next_pc, pj_next_halted, pj_next_err, pj_next_depth, pj_next_tail, pj_next_zf, pj_next_cf, pj_next_mem, pj_next_g, pj_next_getGD, pj_setGD_pc, pj_setGD_halted, pj_setGD_err, pj_setGD_depth, pj_setGD_tail, pj_setGD_zf, pj_setGD_cf, pj_setGD_mem, pj_setGD_g, pj_setMem_pc, pj_setMem_halted, pj_setMem_err, pj_setMem_depth, pj_setMem_tail, pj_setMem_zf, pj_setMem_cf, pj_setMem_mem, pj_setMem_g, pj_setMem_getGD, pj_setZC_pc, pj_setZC_halted, pj_setZC_err, pj_setZC_depth, pj_setZC_tail, pj_setZC_zf, pj_setZC_cf, pj_setZC_mem, pj_setZC_g, pj_setZC_getGD, pj_haltT_pc, pj_haltT_halted, pj_haltT_err, pj_haltT_depth, pj_haltT_tail, pj_haltT_zf, pj_haltT_cf, pj_haltT_mem, pj_haltT_g, pj_haltT_getGD, pj_setPc_pc, pj_setPc_halted, pj_setPc_err, pj_setPc_depth, pj_setPc_tail, pj_setPc_zf, pj_setPc_cf, pj_setPc_mem, pj_setPc_g, pj_setPc_getGD, pj_setGD_getGD, pj_run_zero, replicate_setIfInBounds, condHolds,
        Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, Bool.or_true, Bool.or_false,
        ↓reduceIte, decide_true, decide_false, $ts,*])
      (try first | done | rfl)))

set_option hygiene false in
/-- Close `lhs = rhs` between two forms of the same state (the `halted` flag is known to be clear). -/
macro "fin" : tactic => `(tactic| first
  | rfl
  | (simp only [setZC, setMem, setPc, haltT, next, hh]; first | done | rfl | congr)
  | (simp only [setZC, setMem, setPc, haltT, next, setX, State.setGD, hh]; first | done | rfl | congr))

section
variable (rodata : Array (BitVec 64)) (T : State (BitVec 64)) (hh : T.halted = false)
include hh

theorem exec_rdpid_bv (d : Nat) :
    exec rodata (.rdpid d) T = next (T.setGD d (T.mem rRodata (4 * (T.pc : Int)) &&& 0xffffffff#64)) := by
  simp only [exec, hh, Bool.false_eq_true, ↓reduceIte]; try fin

theorem exec_cpuid_bv :
    exec rodata .cpuid T = next ((((T.setGD 0 (T.mem rRodata (4 * (T.pc : Int) + 0) &&& 0xffffffff#64)).setGD 3
      (T.mem rRodata (4 * (T.pc : Int) + 1) &&& 0xffffffff#64)).setGD 1
      (T.mem rRodata (4 * (T.pc : Int) + 2) &&& 0xffffffff#64)).setGD 2
      (T.mem rRodata (4 * (T.pc : Int) + 3) &&& 0xffffffff#64)) := by
  simp only [exec, hh, Bool.false_eq_true, ↓reduceIte]; try fin

theorem exec_movzxb_bv (d s : Nat) : exec rodata (.movzxb d s) T = next (T.setGD d (T.getGD s &&& 0xff#64)) := by
  simp only [exec, hh, Bool.false_eq_true, ↓reduceIte]; try fin

theorem exec_mov32_bv (d s : Nat) : exec rodata (.mov32 d s) T = next (T.setGD d (T.getGD s &&& 0xffffffff#64)) := by
  simp only [exec, hh, Bool.false_eq_true, ↓reduceIte]; try fin

theorem exec_shr32_bv (d imm : Nat) :
    exec rodata (.shr32 d imm) T = next (T.setGD d ((T.getGD d &&& 0xffffffff#64) >>> (imm % 32))) := by
  simp only [exec, hh, Bool.false_eq_true, ↓reduceIte]; try fin

theorem exec_inc32_bv (d : Nat) :
    exec rodata (.inc32 d) T = next (T.setGD d ((T.getGD d + 1#64) &&& 0xffffffff#64)) := by
  simp only [exec, hh, Bool.false_eq_true, ↓reduceIte]; try fin

theorem exec_setcc_bv (c : Cond) (d : Nat) :
    exec rodata (.setcc c d) T =
      next (T.setGD d ((T.getGD d &&& 0xffffffffffffff00#64) ||| (if condHolds T c then 1#64 else 0#64))) := by
  simp only [exec, hh, Bool.false_eq_true, ↓reduceIte]; try fin

theorem exec_leaw_bv (d off : Nat) : exec rodata (.leaw d off) T = next (T.setGD d (gprWord ⟨rData, off⟩)) := by
  simp only [exec, hh, Bool.false_eq_true, ↓reduceIte]; try fin

theorem exec_movi_bv (d : Nat) (imm : Int) : exec rodata (.movi d imm) T = next (T.setGD d (BitVec.ofInt 64 imm)) := by
  simp only [exec, hh, Bool.false_eq_true, ↓reduceIte]; try fin

theorem exec_xorz_bv (d : Nat) :
    exec rodata (.xorz d) T = next (setZC (T.setGD d 0#64) true false) := by
  simp only [exec, hh, Bool.false_eq_true, ↓reduceIte]; try fin

/-- `cmp r, imm` on a register holding a number. -/
theorem exec_cmpi_bv (a : Nat) (imm : Int) (v : BitVec 64) (hv : T.getGD a = v) (hn : v >>> 56 = 0#64) :
    exec rodata (.cmpi a imm) T =
      next (setZC T (decide ((v.toNat : Int) = imm)) (decide ((v.toNat : Int) < imm))) := by
  simp only [exec, hh, Bool.false_eq_true, ↓reduceIte, withX, gx_numw T a v hv hn, setFlagsSub, Addr.num]
  try fin

/-- `cmp r, r` on two registers holding numbers. -/
theorem exec_cmpr_bv (a b : Nat) (v w : BitVec 64) (hv : T.getGD a = v) (hn : v >>> 56 = 0#64)
    (hw : T.getGD b = w) (hm : w >>> 56 = 0#64) :
    exec rodata (.cmpr a b) T =
      next (setZC T (decide ((v.toNat : Int) = (w.toNat : Int))) (decide ((v.toNat : Int) < (w.toNat : Int)))) := by
  simp only [exec, hh, Bool.false_eq_true, ↓reduceIte, withX, gx_numw T a v hv hn, gx_numw T b w hw hm, setFlagsSub]
  try fin

theorem exec_jcct_taken (c : Cond) (name : String) (hc : condHolds T c = true) :
    exec rodata (.jcct c name) T = haltT T name := by
  simp only [exec, hh, Bool.false_eq_true, ↓reduceIte, hc]; try fin

theorem exec_jcct_not (c : Cond) (name : String) (hc : condHolds T c = false) :
    exec rodata (.jcct c name) T = next T := by
  simp only [exec, hh, Bool.false_eq_true, ↓reduceIte, hc]

theorem exec_jcc_taken (c : Cond) (t : Nat) (hc : condHolds T c = true) : exec rodata (.jcc c t) T = setPc T t := by
  simp only [exec, hh, Bool.false_eq_true, ↓reduceIte, hc]; try fin

theorem exec_jcc_not (c : Cond) (t : Nat) (hc : condHolds T c = false) : exec rodata (.jcc c t) T = next T := by
  simp only [exec, hh, Bool.false_eq_true, ↓reduceIte, hc]; try fin

theorem exec_tailcall_bv (name : String) : exec rodata (.tailcall name) T = haltT T name := by
  simp only [exec, hh, Bool.false_eq_true, ↓reduceIte]; try fin

/-- `push r` with the stack pointer at `sp`. -/
theorem exec_push_bv (r : Nat) (sp : Addr) (hsp : T.getGD 4 = gprWord sp) (hwf : sp.wf) (hal : (sp.off - 8) % 8 = 0)
    (hr : sp.region ≠ rRodata) :
    exec rodata (.push r) T =
      next ((setMem T (memStore T.mem sp.region ((sp.off - 8) / 8) (T.getGD r))).setGD 4
        (gprWord ⟨sp.region, sp.off - 8⟩)) := by
  simp only [exec, hh, Bool.false_eq_true, ↓reduceIte, withX, gx_of_word T 4 sp hsp hwf, withStore, State.storeWords, hal,
    ne_eq, hr, not_false_eq_true, and_self, memStoreFrom]
  try fin

/-- `pop r` with the stack pointer at `sp`. -/
theorem exec_pop_bv (d : Nat) (sp : Addr) (hsp : T.getGD 4 = gprWord sp) (hwf : sp.wf) (hal : sp.off % 8 = 0)
    (hr : sp.region ≠ rRodata) :
    exec rodata (.pop d) T =
      next ((T.setGD d (T.mem sp.region (sp.off / 8))).setGD 4 (gprWord ⟨sp.region, sp.off + 8⟩)) := by
  simp only [exec, hh, Bool.false_eq_true, ↓reduceIte, withX, gx_of_word T 4 sp hsp hwf, withLoad, State.loadWords, hal,
    List.range_one, List.map_cons, List.map_nil, State.read, hr, Int.ofNat_eq_natCast, Int.natCast_zero, Int.add_zero,
    List.headD_cons]
  try fin

/-- `movzx r32, byte ptr [base + idx]`: `base` a pointer, `idx` a number. -/
theorem exec_loadb_bv (d base idx : Nat) (p : Addr) (v : BitVec 64) (hb : T.getGD base = gprWord p) (hwf : p.wf)
    (hi : T.getGD idx = v) (hn : v >>> 56 = 0#64) (hr : p.region ≠ rRodata) :
    exec rodata (.loadb d base idx) T =
      next (T.setGD d ((T.mem p.region ((p.off + (v.toNat : Int)) / 8) >>> (8 * ((p.off + (v.toNat : Int)) % 8).toNat))
        &&& 0xff#64)) := by
  have hal : (p.off + (v.toNat : Int) - (p.off + (v.toNat : Int)) % 8) % 8 = 0 := by omega
  have hdv : (p.off + (v.toNat : Int) - (p.off + (v.toNat : Int)) % 8) / 8 = (p.off + (v.toNat : Int)) / 8 := by omega
  simp only [exec, hh, Bool.false_eq_true, ↓reduceIte, withByteAddr, withX, gx_of_word T base p hb hwf, gx_numw T idx v hi hn,
    byteWord, byteShift, withLoad, State.loadWords, hal, hdv, List.range_one, List.map_cons, List.map_nil, State.read, hr,
    Int.ofNat_eq_natCast, Int.natCast_zero, Int.add_zero, List.headD_cons]
  try fin

/-- A word with the byte at bit position `sh` replaced by the low byte of `x`. -/
def insByteW (w x : BitVec 64) (sh : Nat) : BitVec 64 := (w &&& ~~~(0xff#64 <<< sh)) ||| ((x &&& 0xff#64) <<< sh)

/-- `mov byte ptr [base + idx], r8`: `base` a pointer, `idx` a number. -/
theorem exec_storeb_bv (base idx src : Nat) (p : Addr) (v : BitVec 64) (hb : T.getGD base = gprWord p) (hwf : p.wf)
    (hi : T.getGD idx = v) (hn : v >>> 56 = 0#64) (hr : p.region ≠ rRodata) :
    exec rodata (.storeb base idx src) T =
      next (setMem T (memStore T.mem p.region ((p.off + (v.toNat : Int)) / 8)
        (insByteW (T.mem p.region ((p.off + (v.toNat : Int)) / 8)) (T.getGD src) (8 * ((p.off + (v.toNat : Int)) % 8).toNat)))) := by
  have hal : (p.off + (v.toNat : Int) - (p.off + (v.toNat : Int)) % 8) % 8 = 0 := by omega
  have hdv : (p.off + (v.toNat : Int) - (p.off + (v.toNat : Int)) % 8) / 8 = (p.off + (v.toNat : Int)) / 8 := by omega
  simp only [exec, hh, Bool.false_eq_true, ↓reduceIte, withByteAddr, withX, gx_of_word T base p hb hwf, gx_numw T idx v hi hn,
    byteWord, byteShift, withLoad, State.loadWords, hal, hdv, List.range_one, List.map_cons, List.map_nil, State.read, hr,
    Int.ofNat_eq_natCast, Int.natCast_zero, Int.add_zero, List.headD_cons, withStore, State.storeWords, ne_eq,
    not_false_eq_true, and_self, memStoreFrom]
  try fin

end

/-- One step, with the instruction's effect. -/
theorem step_eq (rodata : Array (BitVec 64)) (prog : Array Instr) (n m : Nat) (T T' : State (BitVec 64)) (i : Instr)
    (hm : m = n + 1) (hh : T.halted = false) (hi : prog.getD T.pc .nop = i) (he : exec rodata i T = T') :
    X86.isa.run rodata prog m T = X86.isa.run rodata prog n T' := by
  subst hm
  simp only [Isa.run, hh, Bool.false_eq_true, ↓reduceIte]
  rw [← he, ← hi]

/-- One step of the fetch-execute loop from a state that has not halted. -/
theorem run_step (rodata : Array (BitVec 64)) (prog : Array Instr) (n : Nat) (T : State (BitVec 64)) (i : Instr)
    (hh : T.halted = false) (hi : prog.getD T.pc .nop = i) :
    X86.isa.run rodata prog (n + 1) T = X86.isa.run rodata prog n (exec rodata i T) := by
  simp only [Isa.run, hh, Bool.false_eq_true, ↓reduceIte]
  rw [← hi]

/-- More fuel after halting changes nothing. -/
theorem run_more (rodata : Array (BitVec 64)) (prog : Array Instr) (n m : Nat) (T : State (BitVec 64)) (h : n ≤ m)
    (hh : (X86.isa.run rodata prog n T).halted = true) :
    X86.isa.run rodata prog m T = X86.isa.run rodata prog n T := by
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
  rw [Isa.run_add, Isa.run_halted _ _ _ _ _ hh]

end Keccaktree.Asm.X86
