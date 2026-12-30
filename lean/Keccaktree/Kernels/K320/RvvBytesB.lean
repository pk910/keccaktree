import Keccaktree.Asm.RiscvChoiceB
import Keccaktree.Kernels.RvvCommonU
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
/-!
# Byte-vector copies of any length on concrete states (`Riscv.isaChB`)

Concrete lemmas for the three `e8` instructions of `Riscv.execChB` (`Asm/RiscvChoiceB.lean`): the byte count
`vl` is whatever the choice `ch8` gives and need not be a multiple of 8.

* `execChB_vsetvlie8_num`: `vsetvli d, a, e8, m<k>` with `a` holding the number `r`: `vl = ch8 k r`;
* `execChB_vle8_part`, `execChB_vse8_part`: the load / store of `vl` bytes with `vl % 8 ≠ 0`
  (`vl / 8` whole words and the low `vl % 8` bytes of one more);
* **`copyB`**: `vle8 d, (b1); vse8 d, (b2)` with any `vl = L ≥ 1`, at any alignment of either address:
  the `L` bytes at `a1` end up at `a2`, every other byte of the memory is unchanged, the general
  registers, `vl` and the control part are kept (stated with `RvvCommonU.StV`, which is a predicate on
  states, not on an instruction set).

The keccak256 analogues (whole words only, `Riscv.exec`): `RiscvBytes.exec_vsetvlie8_num`,
`exec_vle8_conc`, `exec_vse8_conc` (`Kernels/RiscvBytesV.lean`) and `RvvCommonU.StV.copy8`.
-/
namespace Keccaktree.Kernels.K320.RvvBytesB
open Keccaktree.Asm Keccaktree.Asm.X86 Keccaktree.Kernels.RiscvBytes Keccaktree.Kernels.RvvCommonU
open Keccaktree.Asm.Riscv (wordOf byteOf loadBytes joinWords splitWords setGroup setLanes groupWord lane execChB mergeLow
  partWords loMask)

theorem mergeLow_bv (w x : BitVec 64) (r : Nat) : mergeLow w x r = (w &&& ~~~ loMask r) ||| (x &&& loMask r) := rfl

/-- Byte `t` of a merged word: from `x` below `r`, from `w` above. -/
theorem mergeLow_byte (w x : BitVec 64) (r t : Nat) (hr : r < 8) (ht : t < 8) :
    (mergeLow w x r).extractLsb' (8 * t) 8 = if t < r then x.extractLsb' (8 * t) 8 else w.extractLsb' (8 * t) 8 := by
  rw [mergeLow_bv]; unfold loMask
  rcases cases8 r hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases cases8 t ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> bv_decide

theorem partWords_getD (n r : Nat) (keep : BitVec 64) (ws : Nat → BitVec 64) (j : Nat) (hj : j ≤ n) :
    (partWords n r keep ws).getD j 0 = if j < n then ws j else mergeLow keep (ws n) r := by
  unfold partWords
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

/-- `vsetvli d, a, e8, m<lmul>` with `a` holding the number `r`: the choice `ch8 lmul r`. -/
theorem execChB_vsetvlie8_num (V : Nat) (ch : Nat → Nat) (ch8 : Nat → Nat → Nat) (rodata : Array (BitVec 64))
    (S : State (BitVec 64)) (d a lmul : Nat) (r : Int) (hh : S.halted = false) (ha : Riscv.getR S a = gprWord ⟨0, r⟩)
    (h0 : 0 ≤ r) (h1 : r < 2 ^ 55) :
    execChB V ch ch8 rodata (.vsetvlie8 d a lmul) S =
      Riscv.next { Riscv.setR S d (BitVec.ofNat 64 (ch8 lmul r.toNat)) with vl := ch8 lmul r.toNat } := by
  simp only [execChB, hh, Bool.false_eq_true, ↓reduceIte, ha]
  show Riscv.next { Riscv.setR S d (BitVec.ofNat 64 (ch8 lmul (gprWord ⟨0, r⟩).toNat)) with
    vl := ch8 lmul (gprWord ⟨0, r⟩).toNat } = _
  rw [Riscv.gprWord_num_toNat r h0 h1]

/-- A byte-vector store on a concrete state. -/
theorem storeBytes_conc (rodata : Array (BitVec 64)) (S : State (BitVec 64)) (a : Addr) (hr : a.region ≠ rRodata)
    (vs : List (BitVec 64)) (n : Nat) :
    Riscv.storeBytes rodata S a vs n = some { S with mem := vstoreMem S.mem a vs n } := by
  unfold Riscv.storeBytes vstoreMem
  by_cases hk : byteOf a = 0
  · have h0 : a.off % 8 = 0 := by unfold byteOf at hk; omega
    simp only [if_pos hk, State.storeWords, if_pos (And.intro h0 hr)]
  · rw [if_neg hk, if_neg hk, loadWords_wordOf rodata S a hr, loadWords_hi rodata S a hr]
    simp only
    have h1 : (wordOf a).off % 8 = 0 ∧ (wordOf a).region ≠ rRodata := ⟨by simp only [wordOf]; omega, hr⟩
    rw [State.storeWords, if_pos h1]
    rw [show (wordOf a).off / 8 = a.off / 8 by simp only [wordOf]; omega]
    rfl

/-- `vle8` of a byte count that is not a multiple of 8. -/
theorem execChB_vle8_part (V : Nat) (ch : Nat → Nat) (ch8 : Nat → Nat → Nat) (rodata : Array (BitVec 64))
    (S : State (BitVec 64)) (d b : Nat) (a : Addr) (hh : S.halted = false) (hb : S.getGD b = gprWord a) (hwf : a.wf)
    (hr : a.region ≠ rRodata) (hv8 : S.vl % 8 ≠ 0) (hV : 0 < V) :
    execChB V ch ch8 rodata (.vle8 d b) S = Riscv.next (setGroup V S d
      (partWords (S.vl / 8) (S.vl % 8) (groupWord V S d (S.vl / 8))
        (fun j => ((List.range (S.vl / 8 + 1)).map fun (i : Nat) => wordAt (S.mem a.region) (a.off + 8 * (i : Int))).getD j 0))
      (S.vl / 8 + 1)) := by
  simp only [execChB, hh, Bool.false_eq_true, ↓reduceIte, hv8, Arm.withAddr, addr_zero S b a hb hwf, hV,
    loadBytes_conc rodata S a hr]
  rfl

/-- `vse8` of a byte count that is not a multiple of 8: the bytes above `vl` of the last word are kept. -/
theorem execChB_vse8_part (V : Nat) (ch : Nat → Nat) (ch8 : Nat → Nat → Nat) (rodata : Array (BitVec 64))
    (S : State (BitVec 64)) (src b : Nat) (a : Addr) (hh : S.halted = false) (hb : S.getGD b = gprWord a) (hwf : a.wf)
    (hr : a.region ≠ rRodata) (hv8 : S.vl % 8 ≠ 0) (hV : 0 < V) :
    execChB V ch ch8 rodata (.vse8 src b) S = Riscv.next { S with mem := (vstoreMem S.mem a
      (partWords (S.vl / 8) (S.vl % 8) (wordAt (S.mem a.region) (a.off + 8 * ((S.vl / 8 : Nat) : Int)))
        (fun j => groupWord V S src j)) (S.vl / 8 + 1)) } := by
  have hl := loadBytes_conc rodata S ⟨a.region, a.off + 8 * ((S.vl / 8 : Nat) : Int)⟩ hr 1
  simp only [List.range_one, List.map_cons, List.map_nil, Int.natCast_zero, Int.mul_zero, Int.add_zero] at hl
  simp only [execChB, hh, Bool.false_eq_true, ↓reduceIte, hv8, Arm.withAddr, addr_zero S b a hb hwf, hV, hl,
    storeBytes_conc rodata S a hr]

/-! ## The copy `vle8 d, (b1); vse8 d, (b2)` of any number of bytes -/

/-- `M'` is `M` with the `L` bytes at `a1` copied to `a2`: byte for byte, nothing else changed. -/
def CopiedB (M M' : Region → Int → BitVec 64) (a1 a2 : Addr) (L : Nat) : Prop :=
  ∀ (r' : Region) (b : Int), byteAt (M' r') b =
    if r' = a2.region ∧ a2.off ≤ b ∧ b < a2.off + (L : Int) then byteAt (M a1.region) (a1.off + (b - a2.off))
    else byteAt (M r') b

/-- The state after a byte-vector load of the `N` words `ws` into the group at `d`: only vector registers change. -/
theorem loadSt {V : Nat} {T : State (BitVec 64)} {p L : Nat} {R : Nat → BitVec 64} {M : Region → Int → BitVec 64}
    (h : StV T p L R M) (hV : 0 < V) (hV8 : V ≤ 8) (d : Nat) (ws : List (BitVec 64)) (N : Nat)
    (hd : d + (N + V - 1) / V ≤ 32) :
    StV (Riscv.next (setGroup V T d ws N)) (p + 1) L R M ∧
      ∀ j, j < N → groupWord V (Riscv.next (setGroup V T d ws N)) d j = ws.getD j 0 := by
  obtain ⟨v, hv⟩ := setGroup_eq_v V T d ws N
  have g := groupWord_setGroup V hV hV8 T d ws N hd
  rw [hv] at g ⊢
  exact ⟨⟨h.ctl, by show T.pc + 1 = _; rw [h.pc], h.vl, fun r hr => h.regs r hr, h.mem⟩, fun j hj => g j hj⟩

theorem getD_map_range (f : Nat → BitVec 64) (N j : Nat) (hj : j < N) : ((List.range N).map f).getD j 0 = f j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj]; rfl

set_option maxHeartbeats 4000000 in
/-- **`vle8 d, (b1); vse8 d, (b2)` with any `vl = L ≥ 1`** (whole words or not, either address at any
alignment): the `L` bytes at `a1` are copied to `a2`; nothing else in the memory, no general register,
not `vl`, not the control part changes.  `hd`: the `⌈L/8⌉` words fit the register group `d ..` (`d = 24`,
`L ≤ 64·V` bytes at `m8`). -/
theorem copyB (V : Nat) (ch : Nat → Nat) (ch8 : Nat → Nat → Nat) (rodata : Array (BitVec 64))
    {T : State (BitVec 64)} {p L : Nat} {R : Nat → BitVec 64} {M : Region → Int → BitVec 64} (h : StV T p L R M)
    (d b1 b2 : Nat) (a1 a2 : Addr) (hb1 : b1 < 32) (hb2 : b2 < 32) (hR1 : R b1 = gprWord a1) (hR2 : R b2 = gprWord a2)
    (hw1 : a1.wf) (hw2 : a2.wf) (hr1 : a1.region ≠ rRodata) (hr2 : a2.region ≠ rRodata) (hV : 0 < V) (hV8 : V ≤ 8)
    (hL0 : L ≠ 0) (hd : d + ((L + 7) / 8 + V - 1) / V ≤ 32) :
    ∃ M', StV (execChB V ch ch8 rodata (.vse8 d b2) (execChB V ch ch8 rodata (.vle8 d b1) T)) (p + 1 + 1) L R M' ∧
      CopiedB M M' a1 a2 L := by
  by_cases h8 : L % 8 = 0
  · -- whole words
    have hd1 : d + (L / 8 + V - 1) / V ≤ 32 := by
      rw [show (L + 7) / 8 = L / 8 by omega] at hd; exact hd
    have e1 : execChB V ch ch8 rodata (.vle8 d b1) T = Riscv.next (setGroup V T d
        ((List.range (L / 8)).map fun (j : Nat) => wordAt (M a1.region) (a1.off + 8 * (j : Int))) (L / 8)) := by
      rw [Riscv.execChB_vle8_words V ch ch8 rodata d b1 T (by rw [h.vl]; exact h8),
        exec_vle8_conc V rodata T d b1 a1 h.ctl.halted ((h.regs b1 hb1).trans hR1) hw1 hr1 (by rw [h.vl]; exact h8) hV,
        h.vl, h.mem]
    obtain ⟨s1, g1⟩ := loadSt h hV hV8 d ((List.range (L / 8)).map fun (j : Nat) => wordAt (M a1.region) (a1.off + 8 * (j : Int)))
      (L / 8) hd1
    rw [e1]
    generalize Riscv.next (setGroup V T d
        ((List.range (L / 8)).map fun (j : Nat) => wordAt (M a1.region) (a1.off + 8 * (j : Int))) (L / 8)) = T1 at s1 g1
    rw [Riscv.execChB_vse8_words V ch ch8 rodata d b2 T1 (by rw [s1.vl]; exact h8),
      exec_vse8_conc V rodata T1 d b2 a2 s1.ctl.halted ((s1.regs b2 hb2).trans hR2) hw2 hr2 (by rw [s1.vl]; exact h8) hV
        (by rw [s1.vl]; exact hL0)]
    refine ⟨vstoreMem M a2 ((List.range (L / 8)).map fun j => groupWord V T1 d j) (L / 8),
      ⟨(s1.ctl.withMem _).next, by show T1.pc + 1 = _; rw [s1.pc], s1.vl, fun r hr => s1.regs r hr,
        by show vstoreMem T1.mem a2 _ (T1.vl / 8) = _; rw [s1.vl, s1.mem]⟩, ?_⟩
    intro r' b
    rw [byteAt_vstoreMem M a2 _ (L / 8) (by simp) (by omega) r' b]
    by_cases hin : r' = a2.region ∧ a2.off ≤ b ∧ b < a2.off + 8 * ((L / 8 : Nat) : Int)
    · have hi : ((b - a2.off) / 8).toNat < L / 8 := by omega
      rw [if_pos hin, if_pos ⟨hin.1, hin.2.1, by omega⟩, getD_map_range _ _ _ hi, g1 _ hi, getD_map_range _ _ _ hi,
        wordAt_byte _ _ _ (by omega)]
      congr 1; omega
    · rw [if_neg hin, if_neg (fun hh => hin ⟨hh.1, hh.2.1, by omega⟩)]
  · -- `L / 8` whole words and `L % 8` bytes
    have hr8 : L % 8 < 8 := Nat.mod_lt _ (by decide)
    rw [show (L + 7) / 8 = L / 8 + 1 by omega] at hd
    have e1 : execChB V ch ch8 rodata (.vle8 d b1) T = Riscv.next (setGroup V T d
        (partWords (L / 8) (L % 8) (groupWord V T d (L / 8))
          (fun j => ((List.range (L / 8 + 1)).map fun (i : Nat) => wordAt (M a1.region) (a1.off + 8 * (i : Int))).getD j 0))
        (L / 8 + 1)) := by
      rw [execChB_vle8_part V ch ch8 rodata T d b1 a1 h.ctl.halted ((h.regs b1 hb1).trans hR1) hw1 hr1 (by rw [h.vl]; exact h8) hV,
        h.vl, h.mem]
    obtain ⟨s1, g1⟩ := loadSt h hV hV8 d (partWords (L / 8) (L % 8) (groupWord V T d (L / 8))
          (fun j => ((List.range (L / 8 + 1)).map fun (i : Nat) => wordAt (M a1.region) (a1.off + 8 * (i : Int))).getD j 0))
      (L / 8 + 1) hd
    rw [e1]
    generalize Riscv.next (setGroup V T d
        (partWords (L / 8) (L % 8) (groupWord V T d (L / 8))
          (fun j => ((List.range (L / 8 + 1)).map fun (i : Nat) => wordAt (M a1.region) (a1.off + 8 * (i : Int))).getD j 0))
        (L / 8 + 1)) = T1 at s1 g1
    generalize groupWord V T d (L / 8) = keep at g1
    rw [execChB_vse8_part V ch ch8 rodata T1 d b2 a2 s1.ctl.halted ((s1.regs b2 hb2).trans hR2) hw2 hr2 (by rw [s1.vl]; exact h8) hV]
    refine ⟨vstoreMem M a2 (partWords (L / 8) (L % 8) (wordAt (M a2.region) (a2.off + 8 * ((L / 8 : Nat) : Int)))
        (fun j => groupWord V T1 d j)) (L / 8 + 1),
      ⟨(s1.ctl.withMem _).next, by show T1.pc + 1 = _; rw [s1.pc], s1.vl, fun r hr => s1.regs r hr,
        by show vstoreMem T1.mem a2 _ (T1.vl / 8 + 1) = _; rw [s1.vl, s1.mem]⟩, ?_⟩
    intro r' b
    rw [byteAt_vstoreMem M a2 _ (L / 8 + 1) (Riscv.partWords_length _ _ _ _) (by omega) r' b]
    by_cases hin : r' = a2.region ∧ a2.off ≤ b ∧ b < a2.off + 8 * ((L / 8 + 1 : Nat) : Int)
    · have hi : ((b - a2.off) / 8).toNat ≤ L / 8 := by omega
      have ht : ((b - a2.off) % 8).toNat < 8 := by omega
      rw [if_pos hin, partWords_getD _ _ _ _ _ hi]
      by_cases hlt : ((b - a2.off) / 8).toNat < L / 8
      · rw [if_pos hlt, g1 _ (by omega), partWords_getD _ _ _ _ _ hi, if_pos hlt, getD_map_range _ _ _ (by omega),
          wordAt_byte _ _ _ ht, if_pos ⟨hin.1, hin.2.1, by omega⟩]
        congr 1; omega
      · rw [if_neg hlt, mergeLow_byte _ _ _ _ hr8 ht]
        by_cases htr : ((b - a2.off) % 8).toNat < L % 8
        · rw [if_pos htr, g1 _ (by omega), partWords_getD _ _ _ _ _ (Nat.le_refl _), if_neg (Nat.lt_irrefl _),
            mergeLow_byte _ _ _ _ hr8 ht, if_pos htr, getD_map_range _ _ _ (by omega), wordAt_byte _ _ _ ht,
            if_pos ⟨hin.1, hin.2.1, by omega⟩]
          congr 1; omega
        · rw [if_neg htr, wordAt_byte _ _ _ ht, if_neg (fun hh => by omega), hin.1]
          congr 1; omega
    · rw [if_neg hin, if_neg (fun hh => hin ⟨hh.1, hh.2.1, by omega⟩)]

end Keccaktree.Kernels.K320.RvvBytesB
