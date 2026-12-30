import Keccaktree.Kernels.K320.RvvBytesB
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
/-!
# Concrete steps of the keccak320 RVV bounce path under `Riscv.isaChB`

Groundwork for the misaligned keccak320 RVV theorems over `Riscv.isaChB V ch ch8` (any legal choice at
`vsetvli … e64` and at `vsetvli … e8`):

* `stepB`: an instruction that is neither a `vsetvli` nor a byte-vector instruction steps in `isaChB` as in
  `Riscv.isa V`, so every straight-line lemma of `RvvCommonU` (`StV.mv/li/op/opi/slli/addp/subn/br2/brz`,
  stated for `Riscv.isa V`) is used through it (`fun T hT => StV.mv (n := 0) (S := T) hT …`);
* `vsetvliB` (`vsetvli d, a`: `vl = ch r`), `vsetvli8B` (`vsetvli d, a, e8, m<k>`: `vl = ch8 k r` bytes),
  `copy2B` (`vle8; vse8` of any byte count: `RvvBytesB.copyB` along a run);
* **`copy_loopB`**: the input copy loop of the kernels (instructions 20..26)

      20: vsetvli a5, t3, e8, m8    21: vle8 v24, (a3)    22: vse8 v24, (a4)
      23: add a3, a3, a5            24: add a4, a4, a5    25: sub t3, t3, a5    26: bnez t3, 20

  for **any** legal sequence of choices (`LegalVl8 V ch8`), by induction on the bytes left: each pass copies
  `ch8 8 rem ≥ 1` bytes (not necessarily a multiple of 8); `7 · np8 (ch8 8) f rem` steps copy the `rem` bytes
  at `a3` to `a4` (`CopiedB`), leaving every other byte and every register but a3, a4, a5, t3 as they were.
-/
namespace Keccaktree.Kernels.K320.RvvStepsB
open Keccaktree.Asm Keccaktree.Asm.X86 Keccaktree.Kernels.RiscvBytes Keccaktree.Kernels.RvvCommonU
  Keccaktree.Kernels.K320.RvvBytesB
open Keccaktree.Asm.Riscv (setR getR brHolds run_one getR_zero getR_pos setR_pc setR_mem' isaChB execChB LegalVl LegalVl8)

theorem run_oneB (V : Nat) (ch : Nat → Nat) (ch8 : Nat → Nat → Nat) (rodata : Array (BitVec 64))
    (prog : Array Riscv.Instr) (T : State (BitVec 64)) (hh : T.halted = false) :
    (isaChB V ch ch8).run rodata prog 1 T = execChB V ch ch8 rodata (prog.getD T.pc .nop) T := by
  show (if T.halted then T else (isaChB V ch ch8).run rodata prog 0 (execChB V ch ch8 rodata (prog.getD T.pc .nop) T)) = _
  rw [hh]; rfl

theorem isE8_of_usesVlmax (i : Riscv.Instr) (h : i.usesVlmax = false) : i.isE8 = false := by
  cases i <;> simp_all [Riscv.Instr.usesVlmax, Riscv.Instr.isE8]

section steps
variable {V : Nat} {ch : Nat → Nat} {ch8 : Nat → Nat → Nat} {rodata : Array (BitVec 64)} {prog : Array Riscv.Instr}
  {S : State (BitVec 64)} {n p L : Nat} {R : Nat → BitVec 64} {M : Region → Int → BitVec 64}

/-- An instruction without `vl` choice and without byte vectors: the step of `Riscv.isa V`. -/
theorem stepB {p' L' : Nat} {R' : Nat → BitVec 64} {M' : Region → Int → BitVec 64}
    (h : StV ((isaChB V ch ch8).run rodata prog n S) p L R M) (hu : (prog.getD p .nop).usesVlmax = false)
    (hs : ∀ T, StV T p L R M → StV ((Riscv.isa V).run rodata prog 1 T) p' L' R' M') :
    StV ((isaChB V ch ch8).run rodata prog (n + 1) S) p' L' R' M' := by
  rw [Isa.run_add]
  generalize (isaChB V ch ch8).run rodata prog n S = T at h
  have h1 := hs T h
  rw [run_one V rodata prog T h.ctl.halted, h.pc] at h1
  rw [run_oneB V ch ch8 rodata prog T h.ctl.halted, h.pc, Riscv.execChB_not_e8 V ch ch8 rodata _ _ (isE8_of_usesVlmax _ hu),
    Riscv.execCh_not_vset V ch rodata _ _ hu]
  exact h1

/-- `vsetvli d, a` (e64) with `a` holding `r ≥ 0`: `vl = ch r`. -/
theorem vsetvliB (h : StV ((isaChB V ch ch8).run rodata prog n S) p L R M) (d a : Nat) (r : Int)
    (hi : prog.getD p .nop = .vsetvli d a) (hd : d < 32) (ha : a < 32) (ha0 : a ≠ 0) (hR : R a = gprWord ⟨0, r⟩)
    (h0 : 0 ≤ r) (h1 : r < 2 ^ 55) (hle : ch r.toNat ≤ r.toNat) :
    StV ((isaChB V ch ch8).run rodata prog (n + 1) S) (p + 1) (ch r.toNat)
      (if d = 0 then R else upd R d (BitVec.ofNat 64 (ch r.toNat))) M := by
  rw [Isa.run_add]
  generalize (isaChB V ch ch8).run rodata prog n S = T at h
  rw [run_oneB V ch ch8 rodata prog T h.ctl.halted, h.pc, hi, Riscv.execChB_not_e8 V ch ch8 rodata _ _ rfl,
    Riscv.execCh_vsetvli_num V ch rodata T d a r h.ctl.halted ((getR_pos _ a ha0).trans ((h.regs a ha).trans hR)) h0 h1 hle]
  have hx := StV.vlset (h := h) (d := d) (hd := hd) (x := BitVec.ofNat 64 (ch r.toNat)) (m := ch r.toNat)
  by_cases hd0 : d = 0
  · subst hd0
    rw [if_pos rfl]
    simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hx
    exact ⟨hx.1, hx.2.1, rfl, fun r' hr => hx.2.2.1 r' hr, hx.2.2.2⟩
  · rw [if_neg hd0]
    exact ⟨hx.1, hx.2.1, rfl, fun r' hr => (hx.2.2.1 r' hr).trans (by unfold upd; by_cases e : r' = d <;> simp [e, hd0]),
      hx.2.2.2⟩

/-- `vsetvli d, a, e8, m<lmul>` with `a` holding `r ≥ 0`: `vl = ch8 lmul r` bytes. -/
theorem vsetvli8B (h : StV ((isaChB V ch ch8).run rodata prog n S) p L R M) (d a lmul : Nat) (r : Int)
    (hi : prog.getD p .nop = .vsetvlie8 d a lmul) (hd : d < 32) (ha : a < 32) (ha0 : a ≠ 0) (hR : R a = gprWord ⟨0, r⟩)
    (h0 : 0 ≤ r) (h1 : r < 2 ^ 55) :
    StV ((isaChB V ch ch8).run rodata prog (n + 1) S) (p + 1) (ch8 lmul r.toNat)
      (if d = 0 then R else upd R d (BitVec.ofNat 64 (ch8 lmul r.toNat))) M := by
  rw [Isa.run_add]
  generalize (isaChB V ch ch8).run rodata prog n S = T at h
  rw [run_oneB V ch ch8 rodata prog T h.ctl.halted, h.pc, hi,
    execChB_vsetvlie8_num V ch ch8 rodata T d a lmul r h.ctl.halted ((getR_pos _ a ha0).trans ((h.regs a ha).trans hR)) h0 h1]
  have hx := StV.vlset (h := h) (d := d) (hd := hd) (x := BitVec.ofNat 64 (ch8 lmul r.toNat)) (m := ch8 lmul r.toNat)
  by_cases hd0 : d = 0
  · subst hd0
    rw [if_pos rfl]
    simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte] at hx
    exact ⟨hx.1, hx.2.1, rfl, fun r' hr => hx.2.2.1 r' hr, hx.2.2.2⟩
  · rw [if_neg hd0]
    exact ⟨hx.1, hx.2.1, rfl, fun r' hr => (hx.2.2.1 r' hr).trans (by unfold upd; by_cases e : r' = d <;> simp [e, hd0]),
      hx.2.2.2⟩

/-- `vle8 d, (b1); vse8 d, (b2)` along a run: `L ≥ 1` bytes from `a1` to `a2` (`RvvBytesB.copyB`). -/
theorem copy2B (h : StV ((isaChB V ch ch8).run rodata prog n S) p L R M) (d b1 b2 : Nat) (a1 a2 : Addr)
    (hi1 : prog.getD p .nop = .vle8 d b1) (hi2 : prog.getD (p + 1) .nop = .vse8 d b2) (hb1 : b1 < 32) (hb2 : b2 < 32)
    (hR1 : R b1 = gprWord a1) (hR2 : R b2 = gprWord a2) (hw1 : a1.wf) (hw2 : a2.wf) (hr1 : a1.region ≠ rRodata)
    (hr2 : a2.region ≠ rRodata) (hV : 0 < V) (hV8 : V ≤ 8) (hL0 : L ≠ 0) (hd : d + ((L + 7) / 8 + V - 1) / V ≤ 32) :
    ∃ M', StV ((isaChB V ch ch8).run rodata prog (n + 1 + 1) S) (p + 1 + 1) L R M' ∧ CopiedB M M' a1 a2 L := by
  rw [Isa.run_add, Isa.run_add]
  generalize (isaChB V ch ch8).run rodata prog n S = T at h
  obtain ⟨M', hs, hc⟩ := copyB V ch ch8 rodata h d b1 b2 a1 a2 hb1 hb2 hR1 hR2 hw1 hw2 hr1 hr2 hV hV8 hL0 hd
  refine ⟨M', ?_, hc⟩
  rw [run_oneB V ch ch8 rodata prog T h.ctl.halted, h.pc, hi1]
  have hmid : (execChB V ch ch8 rodata (.vle8 d b1) T).halted = false ∧ (execChB V ch ch8 rodata (.vle8 d b1) T).pc = p + 1 := by
    by_cases h8 : L % 8 = 0
    · rw [Riscv.execChB_vle8_words V ch ch8 rodata d b1 T (by rw [h.vl]; exact h8),
        exec_vle8_conc V rodata T d b1 a1 h.ctl.halted ((h.regs b1 hb1).trans hR1) hw1 hr1 (by rw [h.vl]; exact h8) hV]
      obtain ⟨v, hv⟩ := setGroup_eq_v V T d ((List.range (T.vl / 8)).map fun (j : Nat) =>
        wordAt (T.mem a1.region) (a1.off + 8 * (j : Int))) (T.vl / 8)
      rw [hv]; exact ⟨h.ctl.halted, by show T.pc + 1 = _; rw [h.pc]⟩
    · rw [execChB_vle8_part V ch ch8 rodata T d b1 a1 h.ctl.halted ((h.regs b1 hb1).trans hR1) hw1 hr1 (by rw [h.vl]; exact h8) hV]
      obtain ⟨v, hv⟩ := setGroup_eq_v V T d (Riscv.partWords (T.vl / 8) (T.vl % 8) (Riscv.groupWord V T d (T.vl / 8))
        (fun j => ((List.range (T.vl / 8 + 1)).map fun (i : Nat) => wordAt (T.mem a1.region) (a1.off + 8 * (i : Int))).getD j 0))
        (T.vl / 8 + 1)
      rw [hv]; exact ⟨h.ctl.halted, by show T.pc + 1 = _; rw [h.pc]⟩
  rw [run_oneB V ch ch8 rodata prog _ hmid.1, hmid.2, hi2]
  exact hs

end steps

/-! ## The input copy loop, for any legal choices -/

/-- `M'` after two successive copies (disjoint source and destination regions). -/
theorem CopiedB.trans {M M1 M2 : Region → Int → BitVec 64} {r1 r2 : Region} {o1 o2 : Int} {v w : Nat}
    (h1 : CopiedB M M1 ⟨r1, o1⟩ ⟨r2, o2⟩ v) (h2 : CopiedB M1 M2 ⟨r1, o1 + v⟩ ⟨r2, o2 + v⟩ w) (hne : r1 ≠ r2) :
    CopiedB M M2 ⟨r1, o1⟩ ⟨r2, o2⟩ (v + w) := by
  unfold CopiedB at *
  dsimp only at *
  intro r' b
  rw [h2 r' b]
  by_cases c2 : r' = r2 ∧ o2 + (v : Int) ≤ b ∧ b < o2 + (v : Int) + (w : Int)
  · rw [if_pos c2, h1 r1 _, if_neg (fun hh => hne hh.1), if_pos ⟨c2.1, by omega, by push_cast; omega⟩]
    congr 1; omega
  · rw [if_neg c2, h1 r' b]
    by_cases c1 : r' = r2 ∧ o2 ≤ b ∧ b < o2 + (v : Int)
    · rw [if_pos c1, if_pos ⟨c1.1, c1.2.1, by push_cast; omega⟩]
    · rw [if_neg c1, if_neg]
      rintro ⟨e, a, b'⟩
      push_cast at b'
      by_cases hb : b < o2 + (v : Int)
      · exact c1 ⟨e, a, hb⟩
      · exact c2 ⟨e, by omega, by omega⟩

/-- The number of passes of the copy loop for `r` bytes left under the choice `c` (fuel `f ≥ r`). -/
def np8 (c : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, r => if r = 0 then 0 else 1 + np8 c f (r - c r)

theorem np8_zero (c : Nat → Nat) (f : Nat) : np8 c f 0 = 0 := by cases f <;> rfl

/-- The code of the input copy loop. -/
structure CopyProg (prog : Array Riscv.Instr) : Prop where
  p20 : prog.getD 20 .nop = .vsetvlie8 15 28 8
  p21 : prog.getD 21 .nop = .vle8 24 13
  p22 : prog.getD 22 .nop = .vse8 24 14
  p23 : prog.getD 23 .nop = .op 13 13 15 .add
  p24 : prog.getD 24 .nop = .op 14 14 15 .add
  p25 : prog.getD 25 .nop = .op 28 28 15 .sub
  p26 : prog.getD 26 .nop = .br .ne 28 0 20

set_option maxHeartbeats 4000000 in
/-- **The input copy loop under any legal `e8` choice**: from instruction 20 with `rem ≥ 1` bytes left
(`t3`), `a3`/`a4` at byte `k` of the source/destination, `7 · np8 (ch8 8) f rem` steps reach instruction 27
with the `rem` bytes copied. -/
theorem copy_loopB {V : Nat} {ch : Nat → Nat} {ch8 : Nat → Nat → Nat} {rodata : Array (BitVec 64)}
    {prog : Array Riscv.Instr} {S : State (BitVec 64)} (hp : CopyProg prog) (hch8 : LegalVl8 V ch8) (hV : 0 < V)
    (hV8 : V ≤ 8) (r1 r2 : Region) (o1 o2 : Int) (hr1 : r1 ≠ rRodata) (hr2 : r2 ≠ rRodata) (hne : r1 ≠ r2)
    (ho1 : 0 ≤ o1) (ho2 : 0 ≤ o2) :
    ∀ (f rem n k L : Nat) (R : Nat → BitVec 64) (M : Region → Int → BitVec 64),
      StV ((isaChB V ch ch8).run rodata prog n S) 20 L R M → rem ≤ f → 1 ≤ rem →
      R 13 = gprWord ⟨r1, o1 + k⟩ → R 14 = gprWord ⟨r2, o2 + k⟩ → R 28 = gprWord ⟨0, rem⟩ →
      o1 + k + rem < 2 ^ 55 → o2 + k + rem < 2 ^ 55 →
      ∃ (L' : Nat) (R' : Nat → BitVec 64) (M' : Region → Int → BitVec 64),
        StV ((isaChB V ch ch8).run rodata prog (n + 7 * np8 (ch8 8) f rem) S) 27 L' R' M' ∧
        (∀ r, r ≠ 13 → r ≠ 14 → r ≠ 15 → r ≠ 28 → R' r = R r) ∧
        CopiedB M M' ⟨r1, o1 + k⟩ ⟨r2, o2 + k⟩ rem := by
  intro f
  induction f with
  | zero => intro rem n k L R M _ h1 h2; omega
  | succ f ih =>
    intro rem n k L R M h hf hrem h13 h14 h28 hb1 hb2
    rw [show (2 : Int) ^ 55 = 36028797018963968 from rfl] at hb1 hb2
    obtain ⟨v1, v2, v3⟩ := (hch8 8).bounds (by omega) rem hrem
    generalize hv : ch8 8 rem = v at v1 v2 v3
    have hnp : np8 (ch8 8) (f + 1) rem = 1 + np8 (ch8 8) f (rem - v) := by
      show (if rem = 0 then 0 else 1 + np8 (ch8 8) f (rem - ch8 8 rem)) = _
      rw [if_neg (by omega), hv]
    -- 20: vsetvli a5, t3, e8, m8
    have s1 := vsetvli8B h 15 28 8 (rem : Int) hp.p20 (by decide) (by decide) (by decide) h28 (by omega)
      (by rw [show (2 : Int) ^ 55 = 36028797018963968 from rfl]; omega)
    rw [if_neg (by decide), show ((rem : Int)).toNat = rem by omega, hv] at s1
    -- 21, 22: the bytes
    have hd : 24 + ((v + 7) / 8 + V - 1) / V ≤ 32 := by
      have a : ((v + 7) / 8 + V - 1) / V ≤ (8 * V + V - 1) / V := Nat.div_le_div_right (by omega)
      have b : (8 * V + V - 1) / V < 9 := Nat.div_lt_of_lt_mul (by omega)
      omega
    obtain ⟨M1, s2, c1⟩ := copy2B s1 24 13 14 ⟨r1, o1 + k⟩ ⟨r2, o2 + k⟩ hp.p21 hp.p22 (by decide) (by decide)
      (by simp [upd, h13]) (by simp [upd, h14])
      (by show 0 ≤ o1 + (k : Int) ∧ o1 + (k : Int) < 2 ^ 55; rw [show (2 : Int) ^ 55 = 36028797018963968 from rfl]; omega)
      (by show 0 ≤ o2 + (k : Int) ∧ o2 + (k : Int) < 2 ^ 55; rw [show (2 : Int) ^ 55 = 36028797018963968 from rfl]; omega)
      hr1 hr2 hV hV8 (by omega) hd
    -- 23..25: the pointers and the count
    have s3 := stepB s2 (by rw [hp.p23]; rfl) (fun T hT => StV.addp (n := 0) (S := T) hT 13 13 15 ⟨r1, o1 + k⟩ v hp.p23
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp [upd, h13]) (by simp [upd]) (by omega))
    have s4 := stepB s3 (by rw [hp.p24]; rfl) (fun T hT => StV.addp (n := 0) (S := T) hT 14 14 15 ⟨r2, o2 + k⟩ v hp.p24
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp [upd, h14]) (by simp [upd]) (by omega))
    have s5 := stepB s4 (by rw [hp.p25]; rfl) (fun T hT => StV.subn (n := 0) (S := T) hT 28 28 15 (rem : Int) v hp.p25
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp [upd, h28]) (by simp [upd]))
    -- 26: bnez t3
    have s6 := stepB s5 (by rw [hp.p26]; rfl) (fun T hT => StV.brz (n := 0) (S := T) hT .ne 28 20 ((rem : Int) - (v : Int)) hp.p26
      (by decide) (by decide) (by simp [upd])
      (by show 0 ≤ (rem : Int) - (v : Int) ∧ (rem : Int) - (v : Int) < 2 ^ 55
          rw [show (2 : Int) ^ 55 = 36028797018963968 from rfl]; omega))
    generalize hR6 : upd (upd (upd (upd R 15 (BitVec.ofNat 64 v)) 13 (gprWord ⟨r1, o1 + k + v⟩)) 14 (gprWord ⟨r2, o2 + k + v⟩)) 28
      (gprWord ⟨0, (rem : Int) - (v : Int)⟩) = R6 at s6
    have hR6o : ∀ r, r ≠ 13 → r ≠ 14 → r ≠ 15 → r ≠ 28 → R6 r = R r := by
      intro r a b c d; rw [← hR6]; simp [upd, a, b, c, d]
    by_cases hz : rem - v = 0
    · -- the last pass
      have hv' : v = rem := by omega
      rw [if_neg (by simp [brHolds]; omega)] at s6
      rw [hnp, hz, np8_zero, show n + 7 * (1 + 0) = n + 1 + 1 + 1 + 1 + 1 + 1 + 1 from rfl]
      exact ⟨_, _, _, s6, hR6o, by rw [← hv']; exact c1⟩
    · rw [if_pos (by simp [brHolds]; omega)] at s6
      obtain ⟨L', R', M', t1, t2, t3⟩ := ih (rem - v) (n + 1 + 1 + 1 + 1 + 1 + 1 + 1) (k + v) v R6 M1 s6 (by omega) (by omega)
        (by rw [← hR6]; simp [upd]; congr 2; push_cast; omega) (by rw [← hR6]; simp [upd]; congr 2; push_cast; omega)
        (by rw [← hR6]; simp [upd]; congr 2; omega) (by push_cast; omega) (by push_cast; omega)
      refine ⟨L', R', M', ?_, fun r a b c d => (t2 r a b c d).trans (hR6o r a b c d), ?_⟩
      · rw [hnp, show n + 7 * (1 + np8 (ch8 8) f (rem - v)) = n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 7 * np8 (ch8 8) f (rem - v) by omega]
        exact t1
      · have := CopiedB.trans c1 (by
          rw [show o1 + ((k + v : Nat) : Int) = o1 + (k : Int) + (v : Int) by push_cast; omega,
            show o2 + ((k + v : Nat) : Int) = o2 + (k : Int) + (v : Int) by push_cast; omega] at t3
          exact t3) hne
        rw [show v + (rem - v) = rem by omega] at this
        exact this

end Keccaktree.Kernels.K320.RvvStepsB
