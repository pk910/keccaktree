import Keccaktree.Kernels.K320.RvvStepsB
import Keccaktree.Kernels.K320.RvvBase
import Keccaktree.Kernels.K320.LibRvU
import Keccaktree.Asm.RiscvChoiceBCtl
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
/-!
# The keccak320 RVV kernels with misaligned buffers, under any legal vector-length choices

The keccak320 analogue of `Kernels/RvvCommonU.lean`, over `Riscv.isaChB V ch ch8` (`LegalVl V ch` at
`vsetvli … e64`, `LegalVl8 V ch8` at `vsetvli … e8`; byte copies of any length).  `rvv`/`rvv_zvkb` take the
bounce path when `a7 = (a0 | a1) & 7 ≠ 0`:

     7: mv t3, a2        12: vsetvli t0, t3 (e64)     16: slli t3, t0, 6     20..26: the input copy loop
     8: beqz a7, 12      13: li a6, 80                17: slli t4, t0, 4     27: vsetvli zero, t0 (e64)
     9: li t4, 8         14: mv a3, a1                18: add t3, t3, t4     28: mv a3, sp   … body GenM<w> …
    10: bgeu t4, t3, 12  15: beqz a7, 29              19: mv a4, sp
    11: mv t3, t4
     t: li a6, 40; slli t3, t0, 5; slli t4, t0, 3; add a5, t3, t4; bnez a7, t+7
   t+7: vssseg5e64 v0, (sp), a6; vsetvli zero, a5, e8, m8; vle8 v24, (sp); vse8 v24, (a0)
  t+11: add a0, a0, a5; slli t3, t0, 6; slli t4, t0, 4; add t3, t3, t4; add a1, a1, t3; sub a2, a2, t0; bnez a2, 7
  t+18: addi sp, sp, 640; ret                                  (t = 380 rvv, 236 rvv_zvkb)
-/
namespace Keccaktree.Kernels.K320.RvvCommonUB
open Keccaktree.Asm Keccaktree.Asm.X86 Keccaktree.Proof Keccak Keccaktree.Kernels.K320.RvvBase
open Keccaktree.Kernels.K320.RiscvBytes
open Keccaktree.Kernels.RiscvBytes hiding nodeWordsB DigestB nodeWordsB_zero digestB_zero
open Keccaktree.Kernels.RvvCommonU (CtlV StV ofNat_gprWord wordGpr_small num_wf setR0 or_lt8 or_pos vstoreMem_other
  memStoreFrom_other cut_gd envOf_regVar)
open Keccaktree.Kernels.K320.RvvBytesB Keccaktree.Kernels.K320.RvvStepsB
open Keccaktree.Asm.Riscv (setR getR brHolds run_one getR_zero getR_pos setR_pc setR_mem' isaChB execChB LegalVl LegalVl8)

/-- The stack pointer inside the frame (`sp - 640`) and its first word (the bounce buffer). -/
def SPw : Int := 1047936
def BUFw : Int := 130992

theorem spw_wf : (⟨rStack, SPw⟩ : Addr).wf := by decide

/-- The instructions of the bounce path; `t` is the `li a6, 40` after the rounds (rvv 380, rvv_zvkb 236). -/
structure MProgB (prog : Array Riscv.Instr) (t : Nat) : Prop where
  p7 : prog.getD 7 .nop = .mv 28 12
  p8 : prog.getD 8 .nop = .br .eq 17 0 12
  p9 : prog.getD 9 .nop = .li 29 0x8#64
  p10 : prog.getD 10 .nop = .br .geu 29 28 12
  p11 : prog.getD 11 .nop = .mv 28 29
  p12 : prog.getD 12 .nop = .vsetvli 5 28
  p13 : prog.getD 13 .nop = .li 16 0x50#64
  p14 : prog.getD 14 .nop = .mv 13 11
  p15 : prog.getD 15 .nop = .br .eq 17 0 29
  p16 : prog.getD 16 .nop = .opi 28 5 .slli 0x6#64
  p17 : prog.getD 17 .nop = .opi 29 5 .slli 0x4#64
  p18 : prog.getD 18 .nop = .op 28 28 29 .add
  p19 : prog.getD 19 .nop = .mv 14 2
  cp : CopyProg prog
  p27 : prog.getD 27 .nop = .vsetvli 0 5
  q0 : prog.getD t .nop = .li 16 0x28#64
  q1 : prog.getD (t + 1) .nop = .opi 28 5 .slli 0x5#64
  q2 : prog.getD (t + 2) .nop = .opi 29 5 .slli 0x3#64
  q3 : prog.getD (t + 3) .nop = .op 15 28 29 .add
  q4 : prog.getD (t + 4) .nop = .br .ne 17 0 (t + 7)
  q7 : prog.getD (t + 7) .nop = .vssseg 0 2 5 16
  q8 : prog.getD (t + 8) .nop = .vsetvlie8 0 15 8
  q9 : prog.getD (t + 9) .nop = .vle8 24 2
  q10 : prog.getD (t + 10) .nop = .vse8 24 10
  q11 : prog.getD (t + 11) .nop = .op 10 10 15 .add
  q12 : prog.getD (t + 12) .nop = .opi 28 5 .slli 0x6#64
  q13 : prog.getD (t + 13) .nop = .opi 29 5 .slli 0x4#64
  q14 : prog.getD (t + 14) .nop = .op 28 28 29 .add
  q15 : prog.getD (t + 15) .nop = .op 11 11 28 .add
  q16 : prog.getD (t + 16) .nop = .op 12 12 5 .sub
  q17 : prog.getD (t + 17) .nop = .br .ne 12 0 7

section head
variable {V : Nat} {ch : Nat → Nat} {ch8 : Nat → Nat → Nat} {rodata : Array (BitVec 64)} {prog : Array Riscv.Instr} {t : Nat}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
/-- The head of a bounce batch: `mv t3, a2; beqz a7; li t4, 8; bgeu t4, t3; [mv t3, t4]` to the `vsetvli`. -/
theorem headB (hp : MProgB prog t) (S : State (BitVec 64)) (hc : CtlV S) (hpc : S.pc = 7) (r : Int) (hr1 : 1 ≤ r)
    (hr2 : r < 2 ^ 54) (h12 : S.getGD 12 = gprWord ⟨0, r⟩) (a7 : Nat) (h17 : S.getGD 17 = gprWord ⟨0, (a7 : Int)⟩)
    (ha7 : 0 < a7) (ha78 : a7 < 8) :
    ∃ R : Nat → BitVec 64, StV ((isaChB V ch ch8).run rodata prog (if r ≤ 8 then 4 else 5) S) 12 S.vl R S.mem ∧
      R 28 = gprWord ⟨0, min r 8⟩ ∧ ∀ x, x ≠ 28 → x ≠ 29 → R x = S.getGD x := by
  rw [show (2 : Int) ^ 54 = 18014398509481984 from rfl] at hr2
  have s0 : StV ((isaChB V ch ch8).run rodata prog 0 S) 7 S.vl (fun r => S.getGD r) S.mem :=
    ⟨hc, hpc, rfl, fun _ _ => rfl, rfl⟩
  have s1 := stepB s0 (by rw [hp.p7]; rfl) (fun T hT => StV.mv (n := 0) (S := T) hT 28 12 hp.p7 (by decide) (by decide)
    (by decide) (by decide))
  have ha7wf : (⟨0, (a7 : Int)⟩ : Addr).wf := num_wf _ (by omega) (by omega)
  have s2 := stepB s1 (by rw [hp.p8]; rfl) (fun T hT => StV.brz (n := 0) (S := T) hT .eq 17 12 _ hp.p8 (by decide) (by decide)
    (by simp [upd]; exact h17) ha7wf)
  have hbr1 : brHolds .eq (a7 : Int) 0 = false := by simp only [brHolds, beq_eq_false_iff_ne, ne_eq]; omega
  rw [hbr1, if_neg (by decide)] at s2
  have s3 := stepB s2 (by rw [hp.p9]; rfl) (fun T hT => StV.li (n := 0) (S := T) hT 29 0x8#64 hp.p9 (by decide) (by decide))
  have hr0 : (⟨0, r⟩ : Addr).wf := num_wf _ (by omega) (by omega)
  have s4 := stepB s3 (by rw [hp.p10]; rfl) (fun T hT => StV.br2 (n := 0) (S := T) hT .geu 29 28 12 8 r hp.p10 (by decide)
    (by decide) (by decide) (by decide) (by simp [upd]; decide) (by simp [upd]; exact h12) ⟨by decide, by decide⟩ hr0)
  by_cases hr8 : r ≤ 8
  · have hb : brHolds .geu 8 r = true := by simp only [brHolds, decide_eq_true_eq]; omega
    rw [hb, if_pos rfl] at s4
    refine ⟨_, by rw [if_pos hr8]; exact s4, ?_, fun x h28 h29 => ?_⟩
    · simp [upd]; rw [h12]; congr 2; omega
    · simp [upd, h28, h29]
  · have hb : brHolds .geu 8 r = false := by simp only [brHolds, decide_eq_false_iff_not]; omega
    rw [hb, if_neg (by decide)] at s4
    have s5 := stepB s4 (by rw [hp.p11]; rfl) (fun T hT => StV.mv (n := 0) (S := T) hT 28 29 hp.p11 (by decide) (by decide)
      (by decide) (by decide))
    refine ⟨_, by rw [if_neg hr8]; exact s5, ?_, fun x h28 h29 => ?_⟩
    · simp [upd]
      rw [show min r 8 = 8 by omega]; decide
    · simp [upd, h28, h29]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
/-- From the `vsetvli` to the batch body: `vsetvli t0, t3` (`vl = w`, the hardware's choice), `li a6, 80;
mv a3, a1; beqz a7; slli; slli; add (t3 = 80·w); mv a4, sp`, the input copy loop (any legal `e8` choices),
`vsetvli zero, t0`: the `w` nodes' `80·w` bytes are in the bounce buffer. -/
theorem preB (hp : MProgB prog t) (hch8 : LegalVl8 V ch8) (hV : 0 < V) (hV8 : V ≤ 8) (S : State (BitVec 64))
    (k0 L0 : Nat) (R : Nat → BitVec 64) (M : Region → Int → BitVec 64)
    (h : StV ((isaChB V ch ch8).run rodata prog k0 S) 12 L0 R M) (rm : Int) (h28 : R 28 = gprWord ⟨0, rm⟩) (hrm : 1 ≤ rm)
    (hrm8 : rm ≤ 8) (a7 : Nat) (h17 : R 17 = gprWord ⟨0, (a7 : Int)⟩) (ha7 : 0 < a7) (ha78 : a7 < 8)
    (a : Int) (h11 : R 11 = gprWord ⟨rInput, a⟩) (ha0 : 0 ≤ a) (ha1 : a + 640 < 2 ^ 55)
    (h2 : R 2 = gprWord ⟨rStack, SPw⟩) (w : Nat) (hw : ch rm.toNat = w) (hw1 : 1 ≤ w) (hwr : w ≤ rm.toNat)
    (hchw : ch w = w) :
    ∃ (R' : Nat → BitVec 64) (M' : Region → Int → BitVec 64),
      StV ((isaChB V ch ch8).run rodata prog (k0 + 8 + 7 * np8 (ch8 8) (80 * w) (80 * w) + 1) S) 28 w R' M' ∧
      R' 5 = BitVec.ofNat 64 w ∧ R' 16 = 0x50#64 ∧
      (∀ x, x ≠ 5 → x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 16 → x ≠ 28 → x ≠ 29 → R' x = R x) ∧
      CopiedB M M' ⟨rInput, a⟩ ⟨rStack, SPw⟩ (80 * w) := by
  rw [show (2 : Int) ^ 55 = 36028797018963968 from rfl] at ha1
  have s1 := vsetvliB h 5 28 rm hp.p12 (by decide) (by decide) (by decide) h28 (by omega)
    (by rw [show (2 : Int) ^ 55 = 36028797018963968 from rfl]; omega) (by rw [hw]; exact hwr)
  rw [if_neg (by decide), hw] at s1
  have s2 := stepB s1 (by rw [hp.p13]; rfl) (fun T hT => StV.li (n := 0) (S := T) hT 16 0x50#64 hp.p13 (by decide) (by decide))
  have s3 := stepB s2 (by rw [hp.p14]; rfl) (fun T hT => StV.mv (n := 0) (S := T) hT 13 11 hp.p14 (by decide) (by decide)
    (by decide) (by decide))
  have s4 := stepB s3 (by rw [hp.p15]; rfl) (fun T hT => StV.brz (n := 0) (S := T) hT .eq 17 29 (a7 : Int) hp.p15 (by decide)
    (by decide) (by simp [upd]; exact h17) (num_wf _ (by omega) (by omega)))
  have hbr : brHolds .eq (a7 : Int) 0 = false := by simp only [brHolds, beq_eq_false_iff_ne, ne_eq]; omega
  rw [hbr, if_neg (by decide)] at s4
  have s5 := stepB s4 (by rw [hp.p16]; rfl) (fun T hT => StV.slli (n := 0) (S := T) hT 28 5 6 w hp.p16 (by decide) (by decide)
    (by decide) (by decide) (by simp [upd]) (by decide) (by omega))
  have s6 := stepB s5 (by rw [hp.p17]; rfl) (fun T hT => StV.slli (n := 0) (S := T) hT 29 5 4 w hp.p17 (by decide) (by decide)
    (by decide) (by decide) (by simp [upd]) (by decide) (by omega))
  have s7 := stepB s6 (by rw [hp.p18]; rfl) (fun T hT => StV.addp (n := 0) (S := T) hT 28 28 29 ⟨0, ((w * 2 ^ 6 : Nat) : Int)⟩
    (w * 2 ^ 4) hp.p18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [upd]; exact ofNat_gprWord _ (by omega)) (by simp [upd]) (by omega))
  have s8 := stepB s7 (by rw [hp.p19]; rfl) (fun T hT => StV.mv (n := 0) (S := T) hT 14 2 hp.p19 (by decide) (by decide)
    (by decide) (by decide))
  obtain ⟨L9, R9, M9, s9, hR9, c9⟩ := copy_loopB hp.cp hch8 hV hV8 rInput rStack a SPw (by decide) (by decide) (by decide)
    ha0 (by decide) (80 * w) (80 * w) _ 0 _ _ _ s8 (Nat.le_refl _) (by omega)
    (by simp [upd]; exact h11) (by simp [upd]; exact h2)
    (by simp [upd]; congr 2; push_cast; omega)
    (by rw [show (2 : Int) ^ 55 = 36028797018963968 from rfl]; push_cast; omega)
    (by rw [show (2 : Int) ^ 55 = 36028797018963968 from rfl]; unfold SPw; push_cast; omega)
  have s10 := vsetvliB s9 0 5 (w : Int) hp.p27 (by decide) (by decide) (by decide)
    (by rw [hR9 5 (by decide) (by decide) (by decide) (by decide)]; simp [upd]; exact ofNat_gprWord w (by omega))
    (by omega) (by rw [show (2 : Int) ^ 55 = 36028797018963968 from rfl]; omega)
    (by rw [show ((w : Int)).toNat = w by omega, hchw]; exact Nat.le_refl _)
  rw [if_pos rfl, show ((w : Int)).toNat = w by omega, hchw] at s10
  refine ⟨R9, M9, ?_, ?_, ?_, fun x a1 a2 a3 a4 a5 a6 a7' => ?_, ?_⟩
  · rw [show k0 + 8 + 7 * np8 (ch8 8) (80 * w) (80 * w) + 1 =
      k0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 7 * np8 (ch8 8) (80 * w) (80 * w) + 1 by omega]
    exact s10
  · rw [hR9 5 (by decide) (by decide) (by decide) (by decide)]; simp [upd]
  · rw [hR9 16 (by decide) (by decide) (by decide) (by decide)]; simp [upd]
  · rw [hR9 x a2 a3 a4 a6]; simp [upd, a1, a2, a3, a5, a6, a7']
  · simpa using c9

end head

/-! ## The strided segment store and the vector registers along scalar steps -/

theorem strideWords5 (S : State (BitVec 64)) (src n : Nat) (ws : List (BitVec 64)) :
    Riscv.strideWords S src 5 5 n ws = (List.range n).map fun q => Riscv.lane S (src + q % 5) (q / 5) := by
  unfold Riscv.strideWords
  apply List.map_congr_left; intro q _
  rw [if_pos (Nat.mod_lt _ (by decide))]

/-- `vssseg5e64 src, (b), x` with the stride `x = 40` bytes (five words: the segments are contiguous) into an
aligned buffer: the `5·vl` words `lane (src + q % 5) (q / 5)`. -/
theorem exec_vssseg_conc (V : Nat) (rodata : Array (BitVec 64)) (S : State (BitVec 64)) (src b x : Nat) (a : Addr)
    (hh : S.halted = false) (hb : S.getGD b = gprWord a) (hwf : a.wf) (hr : a.region ≠ rRodata) (h0 : a.off % 8 = 0)
    (hx : getR S x = 0x28#64) (hvl : S.vl ≠ 0) :
    Riscv.exec V rodata (.vssseg src b 5 x) S =
      Riscv.next { S with mem := (memStoreFrom S.mem a.region (a.off / 8)
        ((List.range (5 * S.vl)).map fun q => Riscv.lane S (src + q % 5) (q / 5))) } := by
  simp only [Riscv.exec, hh, Bool.false_eq_true, ↓reduceIte, Arm.withAddr, addr_zero S b a hb hwf, hx]
  simp only [show LaneOps.asConst (0x28#64 : BitVec 64) = some 0x28#64 from rfl]
  simp only [show (0x28#64 : BitVec 64).toNat = 40 from rfl, show (40 : Nat) % 8 = 0 from rfl, show (40 : Nat) / 8 = 5 from rfl,
    show (40 : Nat) < 2 ^ 63 from by decide, Nat.le_refl, and_self, ↓reduceIte, if_neg hvl, State.loadWords, if_pos h0,
    State.storeWords, if_pos (And.intro h0 hr), strideWords5]
  rw [show 5 * (S.vl - 1) + 5 = 5 * S.vl by omega, hh]

theorem next_setR_v (T : State (BitVec 64)) (d : Nat) (x : BitVec 64) : (Riscv.next (setR T d x)).v = T.v := by
  show (setR T d x).v = T.v
  unfold setR; split <;> rfl

section tail
variable {V : Nat} {ch : Nat → Nat} {ch8 : Nat → Nat → Nat} {rodata : Array (BitVec 64)} {prog : Array Riscv.Instr} {t : Nat}
  {S : State (BitVec 64)} {n p L : Nat} {R : Nat → BitVec 64} {M : Region → Int → BitVec 64}

/-- A step that keeps the vector registers. -/
theorem stepB_v (h : StV ((isaChB V ch ch8).run rodata prog n S) p L R M) (hu : (prog.getD p .nop).usesVlmax = false)
    (hv : ∀ T, StV T p L R M → (Riscv.exec V rodata (prog.getD p .nop) T).v = T.v) :
    ((isaChB V ch ch8).run rodata prog (n + 1) S).v = ((isaChB V ch ch8).run rodata prog n S).v := by
  rw [Isa.run_add]
  generalize (isaChB V ch ch8).run rodata prog n S = T at h
  rw [run_oneB V ch ch8 rodata prog T h.ctl.halted, h.pc, Riscv.execChB_not_e8 V ch ch8 rodata _ _ (isE8_of_usesVlmax _ hu),
    Riscv.execCh_not_vset V ch rodata _ _ hu]
  exact hv T h

/-- `vssseg5e64 src, (b), x` (stride 40) along a run. -/
theorem vsssegB (h : StV ((isaChB V ch ch8).run rodata prog n S) p L R M) (src b x : Nat) (a : Addr)
    (hi : prog.getD p .nop = .vssseg src b 5 x) (hb : b < 32) (hx : x < 32) (hx0 : x ≠ 0) (hR : R b = gprWord a)
    (hRx : R x = 0x28#64) (hw : a.wf) (hr : a.region ≠ rRodata) (h0 : a.off % 8 = 0) (hL : L ≠ 0) :
    StV ((isaChB V ch ch8).run rodata prog (n + 1) S) (p + 1) L R
      (memStoreFrom M a.region (a.off / 8) ((List.range (5 * L)).map fun q =>
        Riscv.lane ((isaChB V ch ch8).run rodata prog n S) (src + q % 5) (q / 5))) := by
  rw [Isa.run_add]
  generalize (isaChB V ch ch8).run rodata prog n S = T at h ⊢
  rw [run_oneB V ch ch8 rodata prog T h.ctl.halted, h.pc, hi, Riscv.execChB_not_e8 V ch ch8 rodata _ _ rfl,
    Riscv.execCh_not_vset V ch rodata _ _ rfl,
    exec_vssseg_conc V rodata T src b x a h.ctl.halted ((h.regs b hb).trans hR) hw hr h0
      ((getR_pos _ x hx0).trans ((h.regs x hx).trans hRx)) (by rw [h.vl]; exact hL)]
  refine ⟨(h.ctl.withMem _).next, by show T.pc + 1 = _; rw [h.pc], h.vl, fun r hr => h.regs r hr, ?_⟩
  show memStoreFrom T.mem _ _ _ = _
  rw [h.mem, h.vl]

/-- The digest words of the batch in the bounce buffer (`vssseg5e64 v0, (sp), a6`). -/
def bufOutB (M : Region → Int → BitVec 64) (C : State (BitVec 64)) (w : Nat) : Region → Int → BitVec 64 :=
  memStoreFrom M rStack BUFw ((List.range (5 * w)).map fun q => Riscv.lane C (0 + q % 5) (q / 5))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
/-- After the batch body: `li a6, 40; slli; slli; add a5 (= 40·w); bnez a7; vssseg5e64 v0, (sp), a6;
vsetvli zero, a5, e8, m8; vle8 v24, (sp); vse8 v24, (a0); add a0; slli; slli; add; add a1; sub a2, a2, t0;
bnez a2` (16 steps). -/
theorem tailB (hp : MProgB prog t) (hV : 0 < V) (hV8 : V ≤ 8) (C : State (BitVec 64)) (w : Nat) (hc : CtlV C)
    (hpc : C.pc = t) (hvl : C.vl = w) (hw1 : 1 ≤ w) (hwV : w ≤ V) (h8w : ch8 8 (40 * w) = 40 * w)
    (h2 : C.getGD 2 = gprWord ⟨rStack, SPw⟩) (h5 : C.getGD 5 = BitVec.ofNat 64 w)
    (b : Int) (h10 : C.getGD 10 = gprWord ⟨rOutput, b⟩) (hb0 : 0 ≤ b) (hb1 : b + 640 < 2 ^ 55)
    (a : Int) (h11 : C.getGD 11 = gprWord ⟨rInput, a⟩)
    (r : Int) (h12 : C.getGD 12 = gprWord ⟨0, r⟩) (hr : (w : Int) ≤ r) (hr1 : r < 2 ^ 54)
    (a7 : Nat) (h17 : C.getGD 17 = gprWord ⟨0, (a7 : Int)⟩) (ha7 : 0 < a7) (ha78 : a7 < 8) :
    ∃ (L' : Nat) (R' : Nat → BitVec 64) (M' : Region → Int → BitVec 64),
      StV ((isaChB V ch ch8).run rodata prog 16 C) (if r - w = 0 then t + 18 else 7) L' R' M' ∧
      CopiedB (bufOutB C.mem C w) M' ⟨rStack, SPw⟩ ⟨rOutput, b⟩ (40 * w) ∧
      R' 2 = gprWord ⟨rStack, SPw⟩ ∧ R' 10 = gprWord ⟨rOutput, b + ((40 * w : Nat) : Int)⟩ ∧
      R' 11 = gprWord ⟨rInput, a + ((80 * w : Nat) : Int)⟩ ∧ R' 12 = gprWord ⟨0, r - w⟩ ∧ R' 17 = C.getGD 17 ∧
      R' 30 = C.getGD 30 := by
  have hb55 : (2 : Int) ^ 55 = 36028797018963968 := rfl
  rw [show (2 : Int) ^ 54 = 18014398509481984 from rfl] at hr1
  rw [hb55] at hb1
  have s0 : StV ((isaChB V ch ch8).run rodata prog 0 C) t w (fun r => C.getGD r) C.mem := ⟨hc, hpc, hvl, fun _ _ => rfl, rfl⟩
  have s1 := stepB s0 (by rw [hp.q0]; rfl) (fun T hT => StV.li (n := 0) (S := T) hT 16 0x28#64 hp.q0 (by decide) (by decide))
  have v1 := stepB_v s0 (by rw [hp.q0]; rfl) (fun T hT => by
    rw [hp.q0, Riscv.exec_li_eq V rodata T 16 _ hT.ctl.halted]; exact next_setR_v _ _ _)
  have s2 := stepB s1 (by rw [hp.q1]; rfl) (fun T hT => StV.slli (n := 0) (S := T) hT 28 5 5 w hp.q1 (by decide) (by decide)
    (by decide) (by decide) (by simp [upd]; exact h5) (by decide) (by omega))
  have v2 := stepB_v s1 (by rw [hp.q1]; rfl) (fun T hT => by
    rw [hp.q1, Riscv.exec_opi_eq V rodata T 28 5 .slli _ hT.ctl.halted]; exact next_setR_v _ _ _)
  have s3 := stepB s2 (by rw [hp.q2]; rfl) (fun T hT => StV.slli (n := 0) (S := T) hT 29 5 3 w hp.q2 (by decide) (by decide)
    (by decide) (by decide) (by simp [upd]; exact h5) (by decide) (by omega))
  have v3 := stepB_v s2 (by rw [hp.q2]; rfl) (fun T hT => by
    rw [hp.q2, Riscv.exec_opi_eq V rodata T 29 5 .slli _ hT.ctl.halted]; exact next_setR_v _ _ _)
  have s4 := stepB s3 (by rw [hp.q3]; rfl) (fun T hT => StV.addp (n := 0) (S := T) hT 15 28 29 ⟨0, ((w * 2 ^ 5 : Nat) : Int)⟩
    (w * 2 ^ 3) hp.q3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [upd]; exact ofNat_gprWord _ (by omega)) (by simp [upd]) (by omega))
  have v4 := stepB_v s3 (by rw [hp.q3]; rfl) (fun T hT => by
    rw [hp.q3, Riscv.exec_op_eq V rodata T 15 28 29 .add hT.ctl.halted]; exact next_setR_v _ _ _)
  have ha7wf : (⟨0, (a7 : Int)⟩ : Addr).wf := num_wf _ (by omega) (by omega)
  have s5 := stepB s4 (by rw [hp.q4]; rfl) (fun T hT => StV.brz (n := 0) (S := T) hT .ne 17 (t + 7) (a7 : Int) hp.q4 (by decide)
    (by decide) (by simp [upd]; exact h17) ha7wf)
  have v5 := stepB_v s4 (by rw [hp.q4]; rfl) (fun T hT => by
    rw [hp.q4, Riscv.exec_br_num V rodata T .ne 17 0 (t + 7) (a7 : Int) 0 hT.ctl.halted
      ((getR_pos _ 17 (by decide)).trans ((hT.regs 17 (by decide)).trans (by simp [upd]; exact h17))) (getR_zero _) ha7wf
      ⟨by decide, by decide⟩])
  have hbr : brHolds .ne (a7 : Int) 0 = true := by simp only [brHolds, bne_iff_ne, ne_eq]; omega
  rw [hbr, if_pos rfl] at s5
  have hv : ((isaChB V ch ch8).run rodata prog (0 + 1 + 1 + 1 + 1 + 1) C).v = C.v := by
    rw [v5, v4, v3, v2, v1]; rfl
  have s6 := vsssegB s5 0 2 16 ⟨rStack, SPw⟩ hp.q7 (by decide) (by decide) (by decide) (by simp [upd]; exact h2)
    (by simp [upd]) spw_wf (by decide) (by decide) (by omega)
  have hM6 : memStoreFrom C.mem (⟨rStack, SPw⟩ : Addr).region ((⟨rStack, SPw⟩ : Addr).off / 8)
      ((List.range (5 * w)).map fun q => Riscv.lane ((isaChB V ch ch8).run rodata prog (0 + 1 + 1 + 1 + 1 + 1) C) (0 + q % 5) (q / 5)) =
      bufOutB C.mem C w := by
    unfold bufOutB
    show memStoreFrom C.mem rStack (SPw / 8) _ = memStoreFrom C.mem rStack BUFw _
    rw [show SPw / 8 = BUFw by decide]
    congr 1
    apply List.map_congr_left; intro q _
    unfold Riscv.lane State.getV; rw [hv]
  rw [hM6] at s6
  have s7 := vsetvli8B s6 0 15 8 (((w * 2 ^ 5 : Nat) : Int) + ((w * 2 ^ 3 : Nat) : Int)) hp.q8 (by decide) (by decide) (by decide)
    (by simp [upd]) (by omega) (by rw [hb55]; omega)
  rw [if_pos rfl, show (((w * 2 ^ 5 : Nat) : Int) + ((w * 2 ^ 3 : Nat) : Int)).toNat = 40 * w by omega, h8w] at s7
  obtain ⟨M8, s8, c8⟩ := copy2B s7 24 2 10 ⟨rStack, SPw⟩ ⟨rOutput, b⟩ hp.q9 hp.q10 (by decide) (by decide)
    (by simp [upd]; exact h2) (by simp [upd]; exact h10) spw_wf
    (show (0 : Int) ≤ b ∧ b < 2 ^ 55 from ⟨hb0, by rw [hb55]; omega⟩) (by decide) (by show rOutput ≠ rRodata; decide) hV hV8
    (by omega) (by
      have a : ((40 * w + 7) / 8 + V - 1) / V ≤ (8 * V + V - 1) / V := Nat.div_le_div_right (by omega)
      have b' : (8 * V + V - 1) / V < 9 := Nat.div_lt_of_lt_mul (by omega)
      omega)
  have h15 : ∀ Rk : Nat → BitVec 64, Rk 15 = gprWord ⟨0, ((w * 2 ^ 5 : Nat) : Int) + ((w * 2 ^ 3 : Nat) : Int)⟩ →
      Rk 15 = BitVec.ofNat 64 (40 * w) := by
    intro Rk e; rw [e, ofNat_gprWord (40 * w) (by omega)]; congr 2; push_cast; omega
  have s9 := stepB s8 (by rw [hp.q11]; rfl) (fun T hT => StV.addp (n := 0) (S := T) hT 10 10 15 ⟨rOutput, b⟩ (40 * w) hp.q11
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp [upd]; exact h10)
    (h15 _ (by simp [upd])) (by omega))
  have s10 := stepB s9 (by rw [hp.q12]; rfl) (fun T hT => StV.slli (n := 0) (S := T) hT 28 5 6 w hp.q12 (by decide) (by decide)
    (by decide) (by decide) (by simp [upd]; exact h5) (by decide) (by omega))
  have s11 := stepB s10 (by rw [hp.q13]; rfl) (fun T hT => StV.slli (n := 0) (S := T) hT 29 5 4 w hp.q13 (by decide) (by decide)
    (by decide) (by decide) (by simp [upd]; exact h5) (by decide) (by omega))
  have s12 := stepB s11 (by rw [hp.q14]; rfl) (fun T hT => StV.addp (n := 0) (S := T) hT 28 28 29 ⟨0, ((w * 2 ^ 6 : Nat) : Int)⟩
    (w * 2 ^ 4) hp.q14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [upd]; exact ofNat_gprWord _ (by omega)) (by simp [upd]) (by omega))
  have h28 : ∀ Rk : Nat → BitVec 64, Rk 28 = gprWord ⟨0, ((w * 2 ^ 6 : Nat) : Int) + ((w * 2 ^ 4 : Nat) : Int)⟩ →
      Rk 28 = BitVec.ofNat 64 (80 * w) := by
    intro Rk e; rw [e, ofNat_gprWord (80 * w) (by omega)]; congr 2; push_cast; omega
  have s13 := stepB s12 (by rw [hp.q15]; rfl) (fun T hT => StV.addp (n := 0) (S := T) hT 11 11 28 ⟨rInput, a⟩ (80 * w) hp.q15
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp [upd]; exact h11)
    (h28 _ (by simp [upd])) (by omega))
  have s14 := stepB s13 (by rw [hp.q16]; rfl) (fun T hT => StV.subn (n := 0) (S := T) hT 12 12 5 r w hp.q16 (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by simp [upd]; exact h12) (by simp [upd]; exact h5))
  have s15 := stepB s14 (by rw [hp.q17]; rfl) (fun T hT => StV.brz (n := 0) (S := T) hT .ne 12 7 (r - w) hp.q17 (by decide)
    (by decide) (by simp [upd]) (num_wf _ (by omega) (by rw [hb55]; omega)))
  have hpc15 : (if brHolds .ne (r - (w : Int)) 0 then 7 else t + 7 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) =
      if r - w = 0 then t + 18 else 7 := by
    by_cases hz : r - (w : Int) = 0
    · rw [if_pos hz, if_neg (by simp only [brHolds, bne_iff_ne, ne_eq]; omega)]
    · rw [if_neg hz, if_pos (by simp only [brHolds, bne_iff_ne, ne_eq]; omega)]
  rw [hpc15] at s15
  refine ⟨_, _, _, s15, c8, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (simp [upd]; try exact h2)

end tail

/-! ## The bounce batch -/

/-- A misaligned batch body with `vl = w` (`GenM<w>`, proved symbolically, at relocation `rho 0`): from the
`mv a3, sp` (`pc = 28`) to the `li a6, 40` after the rounds (`pc = t`), `len` steps; no `vsetvli` and no
byte-vector instruction on its path (`runB`). -/
structure MBodyB (V : Nat) (rodata : Array (BitVec 64)) (prog : Array Riscv.Instr) (t w len : Nat) where
  ctl0 : List Nat
  sc0 : State (BitVec 64)
  ctlK : List Nat
  scK : State (BitVec 64)
  segAt : State (BitVec 64) → State (BitVec 64)
  hctl0 : ctl0 = [258, 261, 272, 286]
  c258 : cutVar ctl0 sc0 258 = .ptr ⟨rStack, SPw⟩
  c261 : cutVar ctl0 sc0 261 = .const (BitVec.ofNat 64 w)
  c272 : cutVar ctl0 sc0 272 = .const 0x50#64
  c286 : cutVar ctl0 sc0 286 = .const 0x8000000000000000#64
  hsc0 : sc0.g = Vector.replicate 32 ⟨0, 0⟩ ∧ sc0.k = Vector.replicate 8 0 ∧ sc0.zf = false ∧ sc0.cf = false ∧
    sc0.nf = false ∧ sc0.vf = false ∧ sc0.vl = w ∧ sc0.pc = 28 ∧ sc0.depth = 0
  k258 : 258 ∈ ctlK
  k261 : 261 ∈ ctlK
  k286 : 286 ∈ ctlK
  d258 : cutVar ctlK scK 258 = .ptr ⟨rStack, SPw⟩
  d261 : cutVar ctlK scK 261 = .const (BitVec.ofNat 64 w)
  d286 : cutVar ctlK scK 286 = .const 0x8000000000000000#64
  hscK : scK.g = Vector.replicate 32 ⟨0, 0⟩ ∧ scK.k = Vector.replicate 8 0 ∧ scK.zf = false ∧ scK.cf = false ∧
    scK.nf = false ∧ scK.vf = false ∧ scK.vl = w ∧ scK.pc = t ∧ scK.depth = 0
  run : ∀ S0 : State (BitVec 64), relocState (rho 0) (cutOf ctl0 sc0) = cutOf ctl0 S0 → SliceCert.Ok S0 →
    (Riscv.isa V).run rodata prog len S0 = segAt S0 ∧ SliceCert.Ok (segAt S0) ∧
    relocState (rho 0) (cutOf ctlK scK) = cutOf ctlK (segAt S0)
  runB : ∀ (ch : Nat → Nat) (ch8 : Nat → Nat → Nat) (S0 : State (BitVec 64)),
    relocState (rho 0) (cutOf ctl0 sc0) = cutOf ctl0 S0 → SliceCert.Ok S0 →
    (isaChB V ch ch8).run rodata prog len S0 = (Riscv.isa V).run rodata prog len S0
  frame : ∀ S0 : State (BitVec 64), relocState (rho 0) (cutOf ctl0 sc0) = cutOf ctl0 S0 → SliceCert.Ok S0 →
    ∀ r q, (segAt S0).mem r q = S0.mem r q
  moves : ∀ S0 : State (BitVec 64), relocState (rho 0) (cutOf ctl0 sc0) = cutOf ctl0 S0 → SliceCert.Ok S0 →
    ∀ i ∈ ([266, 267, 268, 273] : List Nat), envOf (segAt S0) i = envOf S0 i
  data : ∀ S0 : State (BitVec 64), relocState (rho 0) (cutOf ctl0 sc0) = cutOf ctl0 S0 → SliceCert.Ok S0 →
    ∀ msg : Nat → Nat → BitVec 64, (∀ l f, l < w → f < 10 → S0.mem rStack (BUFw + (10 * l + f : Nat)) = msg l f) →
    ∀ l f, l < w → f < 5 → Riscv.lane (segAt S0) f l = L (Spec.keccakF (absorbNode320 (msg l))) f

/-- The loop head (`p = 7`) or the exit (`p = t + 18`) after `j` of the `c` nodes, misaligned path
(`a7 = mi ||| mo ≠ 0`). -/
structure MidB (mi mo off c : Nat) (input : Int → BitVec 64) (S0 S : State (BitVec 64)) (j p : Nat) : Prop where
  ctl : CtlV S
  pc : S.pc = p
  sp : S.getGD 2 = gprWord ⟨rStack, SPw⟩
  a0 : S.getGD 10 = gprWord ⟨rOutput, mo + 40 * (off + j)⟩
  a1 : S.getGD 11 = gprWord ⟨rInput, mi + 80 * (off + j)⟩
  a2 : S.getGD 12 = gprWord ⟨0, (c : Int) - j⟩
  a7 : S.getGD 17 = gprWord ⟨0, ((mi ||| mo : Nat) : Int)⟩
  t5 : S.getGD 30 = 0x8000000000000000#64
  msg : ∀ q, S.mem rInput q = input q
  pre : ∀ b : Int, b < mo + 40 * off → byteAt (S.mem rOutput) b = byteAt (S0.mem rOutput) b
  dig : ∀ n, n < j → DigestB mi mo input S (off + n)

/-- The steps of a bounce batch of `w` nodes with `r` left (body length `len`) under the `e8` choice `c8`:
head 4/5, `vsetvli` .. `mv a4, sp` 8, the copy loop, `vsetvli zero, t0`, the body, the tail 16. -/
def bStepsB (c8 : Nat → Nat) (r len w : Nat) : Nat :=
  (if r ≤ 8 then 4 else 5) + 8 + 7 * np8 c8 (80 * w) (80 * w) + 1 + len + 16

theorem mem_of_bytes (W W' : Int → BitVec 64) (h : ∀ b, byteAt W b = byteAt W' b) : W = W' := by
  funext q
  apply word_ext
  intro j hj
  rw [← byteAt_word W q j hj, ← byteAt_word W' q j hj]
  exact h _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
/-- **A bounce batch** of `w = ch (min (c - j) 8)` nodes (the hardware's choice): from the loop head after `j`
nodes, `bStepsB …` steps hash nodes `off + j .. off + j + w - 1` and reach the loop head after `j + w`
nodes, or the exit. -/
theorem batchB {V : Nat} {ch : Nat → Nat} {ch8 : Nat → Nat → Nat} {rodata : Array (BitVec 64)} {prog : Array Riscv.Instr}
    {t len : Nat} (hp : MProgB prog t) (hch : LegalVl V ch) (hch8 : LegalVl8 V ch8) (hV : 0 < V) (hV8 : V ≤ 8) (w : Nat)
    (B : MBodyB V rodata prog t w len) (mi mo off c : Nat) (input : Int → BitVec 64) (S0 S : State (BitVec 64)) (j : Nat)
    (hmi : mi < 8) (hmo : mo < 8) (ha7 : 0 < mi ||| mo) (hb : 80 * (off + c) ≤ 2 ^ 54) (hM : MidB mi mo off c input S0 S j 7)
    (hj : j < c) (hw : ch (min (c - j) 8) = w) :
    MidB mi mo off c input S0 ((isaChB V ch ch8).run rodata prog (bStepsB (ch8 8) (c - j) len w) S) (j + w)
      (if c - j - w = 0 then t + 18 else 7) := by
  have hb54 : (2 : Nat) ^ 54 = 18014398509481984 := rfl
  have hb55 : (2 : Int) ^ 55 = 36028797018963968 := rfl
  have hi54 : (2 : Int) ^ 54 = 18014398509481984 := rfl
  have h7 := or_lt8 mi mo hmi hmo
  obtain ⟨hw1, hwr8, hwV⟩ := hch.bounds hV (min (c - j) 8) (by omega)
  rw [hw] at hw1 hwr8 hwV
  have hwr : w ≤ c - j := by omega
  have hchw : ch w = w := (hch w).1 hwV
  have h8w : ch8 8 (40 * w) = 40 * w := (hch8 8 (40 * w)).1 (by omega)
  -- the head and the copy into the buffer
  obtain ⟨R, s12, h28, hR⟩ := headB (V := V) (ch := ch) (ch8 := ch8) (rodata := rodata) hp S hM.ctl hM.pc ((c : Int) - j)
    (by omega) (by rw [hi54]; omega) hM.a2 (mi ||| mo) hM.a7 ha7 h7
  obtain ⟨R', M', sH, hR'5, hR'16, hR', c9⟩ := preB hp hch8 hV hV8 S _ S.vl R S.mem s12 (min ((c : Int) - j) 8) h28 (by omega)
    (by omega) (mi ||| mo) ((hR 17 (by decide) (by decide)).trans hM.a7) ha7 h7 ((mi : Int) + 80 * ((off + j : Nat) : Int))
    ((hR 11 (by decide) (by decide)).trans (hM.a1.trans (congrArg (fun o => gprWord ⟨rInput, o⟩) (by push_cast; omega))))
    (by omega) (by rw [hb55]; push_cast; omega) ((hR 2 (by decide) (by decide)).trans hM.sp) w
    (by rw [show (min ((c : Int) - j) 8).toNat = min (c - j) 8 by omega]; exact hw) hw1 (by omega) hchw
  unfold CopiedB at c9
  dsimp only at c9
  generalize hH : (isaChB V ch ch8).run rodata prog
    ((if (c : Int) - j ≤ 8 then 4 else 5) + 8 + 7 * np8 (ch8 8) (80 * w) (80 * w) + 1) S = H at sH
  have hHg : ∀ x, x < 32 → x ≠ 5 → x ≠ 13 → x ≠ 14 → x ≠ 15 → x ≠ 16 → x ≠ 28 → x ≠ 29 → H.getGD x = S.getGD x := by
    intro x hx a1 a2 a3 a4 a5 a6 a7'; rw [sH.regs x hx, hR' x a1 a2 a3 a4 a5 a6 a7', hR x a6 a7']
  -- the batch body's start cut
  have hρ := rho_ok 0
  have hc0 : relocState (rho 0) (cutOf B.ctl0 B.sc0) = cutOf B.ctl0 H := by
    apply relocState_cutOf (rho 0) B.ctl0 B.sc0 H
    · intro i hi
      rw [B.hctl0] at hi
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · rw [cutVar_ptr_of B.ctl0 H 258 ⟨rStack, SPw⟩ (by rw [B.hctl0]; decide)
          ((envOf_gdVar H 2 (by decide)).trans ((hHg 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hM.sp)) spw_wf (by decide),
          B.c258, reloc_ptr_stack]
      · rw [Riscv.cutVar_const_of B.ctl0 H 261 (BitVec.ofNat 64 w) (by rw [B.hctl0]; decide)
          ((envOf_gdVar H 5 (by decide)).trans ((sH.regs 5 (by decide)).trans hR'5)) (wordGpr_small w (by omega)), B.c261,
          rho_const]
      · rw [Riscv.cutVar_const_of B.ctl0 H 272 0x50#64 (by rw [B.hctl0]; decide)
          ((envOf_gdVar H 16 (by decide)).trans ((sH.regs 16 (by decide)).trans hR'16)) (by decide), B.c272, rho_const]
      · rw [Riscv.cutVar_const_of B.ctl0 H 286 0x8000000000000000#64 (by rw [B.hctl0]; decide)
          ((envOf_gdVar H 30 (by decide)).trans ((hHg 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hM.t5)) (by decide),
          B.c286, rho_const]
    · intro i hi h; rw [B.hctl0] at hi; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hi; omega
    · obtain ⟨g, k, z, cc, nf, v, d, -⟩ := sH.ctl
      obtain ⟨g', k', z', cc', nf', v', l', p', d'⟩ := B.hsc0
      exact ⟨g.trans g'.symm, k.trans k'.symm, z.trans z'.symm, cc.trans cc'.symm, nf.trans nf'.symm, v.trans v'.symm,
        sH.vl.trans l'.symm, sH.pc.trans p'.symm, d.trans d'.symm⟩
  have hokH : SliceCert.Ok H := sH.ctl.ok
  have sr := B.run H hc0 hokH
  have srB := B.runB ch ch8 H hc0 hokH
  have fr := B.frame H hc0 hokH
  have mv := B.moves H hc0 hokH
  -- the node words in the buffer
  have hm : S.mem rInput = input := funext hM.msg
  have hbuf : ∀ l f, l < w → f < 10 → H.mem rStack (BUFw + (10 * l + f : Nat)) = nodeWordsB input mi (off + j + l) f := by
    intro l f hl hf
    rw [sH.mem, word_of_bytes (M' rStack) (S.mem rInput) (BUFw + ((10 * l + f : Nat) : Int))
      ((mi : Int) + 80 * ((off + j : Nat) : Int) + 8 * ((10 * l + f : Nat) : Int)) (fun i hi => by
        rw [c9 rStack _, if_pos ⟨rfl, by unfold SPw BUFw; push_cast; omega, by unfold SPw BUFw; push_cast; omega⟩]
        congr 1; unfold SPw BUFw; push_cast; omega), hm]
    unfold nodeWordsB
    congr 1
    push_cast; omega
  have dat := B.data H hc0 hokH (fun l f => nodeWordsB input mi (off + j + l) f) hbuf
  generalize hC : B.segAt H = C at sr fr mv dat
  obtain ⟨hrunC, hokC, hcutC⟩ := sr
  -- the state after the body
  have hCf := cut_fields _ _ _ _ hcutC
  have hCtl : CtlV C := by
    obtain ⟨g, k, z, cc, nf, v, l, p, d⟩ := hCf
    obtain ⟨g', k', z', cc', nf', v', l', p', d'⟩ := B.hscK
    exact ⟨g.trans g', k.trans k', z.trans z', cc.trans cc', nf.trans nf', v.trans v', d.trans d', hokC.1, hokC.2.1, hokC.2.2⟩
  have hCpc : C.pc = t := hCf.2.2.2.2.2.2.2.1.trans B.hscK.2.2.2.2.2.2.2.1
  have hCvl : C.vl = w := hCf.2.2.2.2.2.2.1.trans B.hscK.2.2.2.2.2.2.1
  have hC2 : C.getGD 2 = gprWord ⟨rStack, SPw⟩ := by
    have := cut_gd (rho 0) hρ B.ctlK B.scK C hcutC 2 (by decide) B.k258 _ B.d258 (reloc_ptr_stack 0 _)
    rw [← envOf_gdVar C 2 (by decide)]; exact cut_ptr B.ctlK C 258 B.k258 _ this
  have hC5 : C.getGD 5 = BitVec.ofNat 64 w := by
    have := cut_gd (rho 0) hρ B.ctlK B.scK C hcutC 5 (by decide) B.k261 _ B.d261 (rho_const 0 _)
    rw [← envOf_gdVar C 5 (by decide)]; exact cut_const B.ctlK C 261 B.k261 _ this
  have hC30 : C.getGD 30 = 0x8000000000000000#64 := by
    have := cut_gd (rho 0) hρ B.ctlK B.scK C hcutC 30 (by decide) B.k286 _ B.d286 (rho_const 0 _)
    rw [← envOf_gdVar C 30 (by decide)]; exact cut_const B.ctlK C 286 B.k286 _ this
  have hCmv : ∀ x, x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 17 → C.getGD x = S.getGD x := by
    intro x hx
    have hx' : 256 + x ∈ ([266, 267, 268, 273] : List Nat) := by rcases hx with rfl | rfl | rfl | rfl <;> decide
    rw [← envOf_gdVar C x (by omega), mv _ hx', envOf_gdVar H x (by omega),
      hHg x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  -- the tail
  obtain ⟨LU, R'', MU, sU, cU, hU2, hU10, hU11, hU12, hU17, hU30⟩ := tailB (ch := ch) (ch8 := ch8) (rodata := rodata) hp hV hV8 C w
    hCtl hCpc hCvl hw1 hwV h8w hC2 hC5
    ((mo : Int) + 40 * ((off + j : Nat) : Int)) ((hCmv 10 (by decide)).trans (hM.a0.trans (congrArg (fun o => gprWord ⟨rOutput, o⟩)
      (by push_cast; omega)))) (by omega) (by rw [hb55]; push_cast; omega)
    ((mi : Int) + 80 * ((off + j : Nat) : Int)) ((hCmv 11 (by decide)).trans (hM.a1.trans (congrArg (fun o => gprWord ⟨rInput, o⟩)
      (by push_cast; omega))))
    ((c : Int) - j) ((hCmv 12 (by decide)).trans hM.a2) (by omega) (by rw [hi54]; omega)
    (mi ||| mo) ((hCmv 17 (by decide)).trans hM.a7) ha7 h7
  unfold CopiedB at cU
  dsimp only at cU
  have hrun : (isaChB V ch ch8).run rodata prog (bStepsB (ch8 8) (c - j) len w) S = (isaChB V ch ch8).run rodata prog 16 C := by
    rw [show bStepsB (ch8 8) (c - j) len w =
        ((if (c : Int) - j ≤ 8 then 4 else 5) + 8 + 7 * np8 (ch8 8) (80 * w) (80 * w) + 1) + len + 16 by
      unfold bStepsB; split <;> split <;> omega,
      Isa.run_add, Isa.run_add, hH, srB, hrunC]
  rw [hrun]
  generalize hU : (isaChB V ch ch8).run rodata prog 16 C = U at sU
  -- memory: the input region and the output bytes
  have hCmem : C.mem = H.mem := funext fun r => funext fun q => fr r q
  have hUin : ∀ q, U.mem rInput q = input q := by
    have e : U.mem rInput = S.mem rInput := by
      apply mem_of_bytes
      intro x
      rw [sU.mem, cU rInput x, if_neg (fun hh => absurd hh.1 (by decide)),
        show bufOutB C.mem C w rInput = C.mem rInput from memStoreFrom_other _ _ _ _ _ (by decide), hCmem, sH.mem,
        c9 rInput x, if_neg (fun hh => absurd hh.1 (by decide))]
    intro q; rw [e]; exact hM.msg q
  have hUout : ∀ x : Int, byteAt (U.mem rOutput) x =
      if (mo : Int) + 40 * ((off + j : Nat) : Int) ≤ x ∧ x < (mo : Int) + 40 * ((off + j : Nat) : Int) + ((40 * w : Nat) : Int)
      then (L (Spec.keccakF (absorbNode320 (nodeWordsB input mi (off + j + ((x - ((mo : Int) + 40 * ((off + j : Nat) : Int))) / 40).toNat))))
        (((x - ((mo : Int) + 40 * ((off + j : Nat) : Int))) / 8 % 5).toNat)).extractLsb'
          (8 * ((x - ((mo : Int) + 40 * ((off + j : Nat) : Int))) % 8).toNat) 8
      else byteAt (S.mem rOutput) x := by
    intro x
    rw [sU.mem, cU rOutput x]
    by_cases hx : (mo : Int) + 40 * ((off + j : Nat) : Int) ≤ x ∧ x < (mo : Int) + 40 * ((off + j : Nat) : Int) + ((40 * w : Nat) : Int)
    · rw [if_pos ⟨rfl, hx⟩, if_pos hx]
      generalize hk : ((x - ((mo : Int) + 40 * ((off + j : Nat) : Int))) / 8).toNat = k
      have hk5 : k < 5 * w := by omega
      unfold byteAt
      rw [show (SPw + (x - ((mo : Int) + 40 * ((off + j : Nat) : Int)))) / 8 = BUFw + (k : Int) by unfold SPw BUFw; omega,
        show (SPw + (x - ((mo : Int) + 40 * ((off + j : Nat) : Int)))) % 8 = (x - ((mo : Int) + 40 * ((off + j : Nat) : Int))) % 8 by
          unfold SPw; omega]
      unfold bufOutB
      rw [memStoreFrom_get, if_pos ⟨rfl, by omega, by simp; omega⟩, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range (by omega)]
      simp only [Option.map_some, Option.getD_some]
      rw [show (BUFw + (k : Int) - BUFw).toNat = k by omega]
      rw [Nat.zero_add, dat (k / 5) (k % 5) (by omega) (Nat.mod_lt _ (by decide))]
      have e1 : ((x - ((mo : Int) + 40 * ((off + j : Nat) : Int))) / 40).toNat = k / 5 := by omega
      have e2 : (((x - ((mo : Int) + 40 * ((off + j : Nat) : Int))) / 8 % 5).toNat) = k % 5 := by omega
      rw [e1, e2]
    · rw [if_neg (fun hh => hx hh.2), if_neg hx,
        show bufOutB C.mem C w rOutput = C.mem rOutput from memStoreFrom_other _ _ _ _ _ (by decide), hCmem, sH.mem,
        c9 rOutput x, if_neg (fun hh => absurd hh.1 (by decide))]
  refine ⟨sU.ctl, ?_, sU.regs 2 (by decide) |>.trans hU2, ?_, ?_, ?_, ?_, ?_, hUin, fun x hx => ?_, fun n hn => ?_⟩
  · rw [sU.pc]
    by_cases hz : c - j - w = 0
    · rw [if_pos (by omega), if_pos hz]
    · rw [if_neg (by omega), if_neg hz]
  · rw [sU.regs 10 (by decide), hU10]; exact congrArg (fun o => gprWord ⟨rOutput, o⟩) (by push_cast; omega)
  · rw [sU.regs 11 (by decide), hU11]; exact congrArg (fun o => gprWord ⟨rInput, o⟩) (by push_cast; omega)
  · rw [sU.regs 12 (by decide), hU12]; exact congrArg (fun o => gprWord ⟨0, o⟩) (by push_cast; omega)
  · rw [sU.regs 17 (by decide), hU17]; exact (hCmv 17 (by decide)).trans hM.a7
  · rw [sU.regs 30 (by decide), hU30]; exact hC30
  · rw [hUout, if_neg (by push_cast; omega)]; exact hM.pre x hx
  · intro t' ht'
    by_cases hnj : n < j
    · rw [hUout, if_neg (by push_cast; omega)]; exact hM.dig n hnj t' ht'
    · rw [hUout, if_pos (by push_cast; omega)]
      have e0 : off + j + (((mo : Int) + 40 * ((off + n : Nat) : Int) + (t' : Int) - ((mo : Int) + 40 * ((off + j : Nat) : Int))) / 40).toNat
          = off + n := by push_cast; omega
      have e1 : ((((mo : Int) + 40 * ((off + n : Nat) : Int) + (t' : Int) - ((mo : Int) + 40 * ((off + j : Nat) : Int))) / 8 % 5).toNat)
          = t' / 8 := by push_cast; omega
      have e2 : (((mo : Int) + 40 * ((off + n : Nat) : Int) + (t' : Int) - ((mo : Int) + 40 * ((off + j : Nat) : Int))) % 8).toNat
          = t' % 8 := by push_cast; omega
      rw [e0, e1, e2, absorbNode320_keccak, squeezeByte_eq]

/-! ## Entry, exit and the loop -/

/-- The frame's instructions. -/
structure MFrameB (prog : Array Riscv.Instr) (t : Nat) : Prop where
  p1 : prog.getD 1 .nop = .br .eq 12 0 (t + 19)
  p2 : prog.getD 2 .nop = .opi 2 2 .addi 0xfffffffffffffd80#64
  p3 : prog.getD 3 .nop = .li 30 0x1#64
  p4 : prog.getD 4 .nop = .opi 30 30 .slli 0x3f#64
  p5 : prog.getD 5 .nop = .op 17 10 11 .or
  p6 : prog.getD 6 .nop = .opi 17 17 .andi 0x7#64
  q18 : prog.getD (t + 18) .nop = .opi 2 2 .addi 0x280#64
  q19 : prog.getD (t + 19) .nop = .ret

theorem a7_val (mi mo : Nat) (hmi : mi < 8) (hmo : mo < 8) (x : Nat) :
    (gprWord ⟨rOutput, (mo : Int) + 40 * (x : Int)⟩ ||| gprWord ⟨rInput, (mi : Int) + 80 * (x : Int)⟩) &&& 7#64 =
      gprWord ⟨0, ((mi ||| mo : Nat) : Int)⟩ := by
  rw [BitVec.and_or_distrib_right, andi7_gprWord, andi7_gprWord]
  show BitVec.ofInt 64 (((mo : Int) + 40 * (x : Int)) % 8) ||| BitVec.ofInt 64 (((mi : Int) + 80 * (x : Int)) % 8) =
    BitVec.ofInt 64 ((mi ||| mo : Nat) : Int)
  rw [show ((mo : Int) + 40 * (x : Int)) % 8 = ((mo : Nat) : Int) by omega,
    show ((mi : Int) + 80 * (x : Int)) % 8 = ((mi : Nat) : Int) by omega, BitVec.ofInt_natCast, BitVec.ofInt_natCast,
    BitVec.ofInt_natCast]
  rcases cases8 mi hmi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases cases8 mo hmo with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

section loop
variable {V : Nat} {ch : Nat → Nat} {ch8 : Nat → Nat → Nat} {rodata : Array (BitVec 64)} {prog : Array Riscv.Instr} {t len : Nat}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
/-- **The frame set-up** on the misaligned path (`c ≥ 1`): six steps to the loop head with nothing done. -/
theorem entryB (hf : MFrameB prog t) (mi mo off c : Nat) (input : Int → BitVec 64) (S : State (BitVec 64)) (hmi : mi < 8)
    (hmo : mo < 8) (hE : LibRvU.EntryRU mi mo off c input S) (hpc : S.pc = 1) (hc : 0 < c) (hb : 80 * (off + c) ≤ 2 ^ 54) :
    MidB mi mo off c input S ((isaChB V ch ch8).run rodata prog 6 S) 0 7 := by
  obtain ⟨⟨g, k, z, cf, nf, vf, vl, d⟩, ⟨he, hh, ht⟩, ha2, hsp, ha1, ha0, hin⟩ := hE
  have hb54 : (2 : Nat) ^ 54 = 18014398509481984 := rfl
  have hc0 : CtlV S := ⟨g, k, z, cf, nf, vf, d, he, hh, ht⟩
  have s0 : StV ((isaChB V ch ch8).run rodata prog 0 S) 1 S.vl (fun r => S.getGD r) S.mem := ⟨hc0, hpc, rfl, fun _ _ => rfl, rfl⟩
  have s1 := stepB s0 (by rw [hf.p1]; rfl) (fun T hT => StV.brz (n := 0) (S := T) hT .eq 12 (t + 19) (c : Int) hf.p1 (by decide)
    (by decide) ha2 (num_wf _ (by omega) (by rw [show (2 : Int) ^ 55 = 36028797018963968 from rfl]; omega)))
  rw [if_neg (by simp only [brHolds, beq_iff_eq]; omega)] at s1
  have s2 := stepB s1 (by rw [hf.p2]; rfl) (fun T hT => StV.opi (n := 0) (S := T) hT 2 2 .addi _ hf.p2 (by decide) (by decide)
    (by decide) (by decide))
  have s3 := stepB s2 (by rw [hf.p3]; rfl) (fun T hT => StV.li (n := 0) (S := T) hT 30 0x1#64 hf.p3 (by decide) (by decide))
  have s4 := stepB s3 (by rw [hf.p4]; rfl) (fun T hT => StV.opi (n := 0) (S := T) hT 30 30 .slli _ hf.p4 (by decide) (by decide)
    (by decide) (by decide))
  have s5 := stepB s4 (by rw [hf.p5]; rfl) (fun T hT => StV.op (n := 0) (S := T) hT 17 10 11 .or hf.p5 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide))
  have s6 := stepB s5 (by rw [hf.p6]; rfl) (fun T hT => StV.opi (n := 0) (S := T) hT 17 17 .andi _ hf.p6 (by decide) (by decide)
    (by decide) (by decide))
  refine ⟨s6.ctl, s6.pc, ?_, ?_, ?_, ?_, ?_, ?_, fun q => by rw [s6.mem]; exact hin q, fun b _ => by rw [s6.mem],
    fun n hn => absurd hn (Nat.not_lt_zero _)⟩
  · rw [s6.regs 2 (by decide)]; simp [upd]; rw [hsp]
    show gprWord ⟨rStack, 1048576⟩ + 0xfffffffffffffd80#64 = _
    rw [gprWord_add_const]; rfl
  · rw [s6.regs 10 (by decide)]; simp [upd]; rw [ha0]; try exact congrArg (fun o => gprWord ⟨rOutput, o⟩) (by omega)
  · rw [s6.regs 11 (by decide)]; simp [upd]; rw [ha1]; try exact congrArg (fun o => gprWord ⟨rInput, o⟩) (by omega)
  · rw [s6.regs 12 (by decide)]; simp [upd]; rw [ha2]; try exact congrArg (fun o => gprWord ⟨0, o⟩) (by omega)
  · rw [s6.regs 17 (by decide)]; simp only [upd, ↓reduceIte, if_neg (show (10 : Nat) ≠ 17 by decide)]
    simp
    rw [ha0, ha1]
    show (gprWord ⟨rOutput, (mo : Int) + 40 * (off : Int)⟩ ||| gprWord ⟨rInput, (mi : Int) + 80 * (off : Int)⟩) &&& 7#64 = _
    exact a7_val mi mo hmi hmo off
  · rw [s6.regs 30 (by decide)]; simp [upd]; decide

/-- The exit: `addi sp, sp, 640; ret` halts with the memory unchanged. -/
theorem exitB (hf : MFrameB prog t) (mi mo off c : Nat) (input : Int → BitVec 64) (S0 U : State (BitVec 64)) (j : Nat)
    (hM : MidB mi mo off c input S0 U j (t + 18)) :
    ((isaChB V ch ch8).run rodata prog 2 U).halted = true ∧ ((isaChB V ch ch8).run rodata prog 2 U).err = false ∧
    ((isaChB V ch ch8).run rodata prog 2 U).tail = none ∧ ((isaChB V ch ch8).run rodata prog 2 U).mem = U.mem := by
  have s0 : StV ((isaChB V ch ch8).run rodata prog 0 U) (t + 18) U.vl (fun r => U.getGD r) U.mem :=
    ⟨hM.ctl, hM.pc, rfl, fun _ _ => rfl, rfl⟩
  have s1 := stepB s0 (by rw [hf.q18]; rfl) (fun T hT => StV.opi (n := 0) (S := T) hT 2 2 .addi _ hf.q18 (by decide) (by decide)
    (by decide) (by decide))
  generalize hT : (isaChB V ch ch8).run rodata prog (0 + 1) U = T at s1
  have e : (isaChB V ch ch8).run rodata prog 2 U = { T with halted := true } := by
    rw [show 2 = (0 + 1) + 1 from rfl, Isa.run_add, hT, run_oneB V ch ch8 rodata prog T s1.ctl.halted,
      show prog.getD T.pc .nop = .ret by rw [s1.pc]; exact hf.q19, Riscv.execChB_not_e8 V ch ch8 rodata _ _ rfl,
      Riscv.execCh_not_vset V ch rodata _ _ rfl, Riscv.exec_ret_eq V rodata T s1.ctl.halted]
  rw [e]
  exact ⟨rfl, s1.ctl.2.2.2.2.2.2.2.1, s1.ctl.2.2.2.2.2.2.2.2.2, s1.mem⟩

/-- The steps of the batches with `r` nodes left (fuel `f ≥ r`) under the choices `ch` (`e64`) and `c8`
(`e8, m8`): each batch has `ch (min r 8)` nodes. -/
def stepsB (ch : Nat → Nat) (c8 : Nat → Nat) (len : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, r => if r = 0 then 0 else bStepsB c8 r len (ch (min r 8)) + stepsB ch c8 len f (r - ch (min r 8))

theorem stepsB_zero (ch : Nat → Nat) (c8 : Nat → Nat) (len f : Nat) : stepsB ch c8 len f 0 = 0 := by cases f <;> rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
/-- **The loop**: from the loop head after `j` nodes, the remaining batches reach the exit with every digest. -/
theorem loopB (hp : MProgB prog t) (hch : LegalVl V ch) (hch8 : LegalVl8 V ch8) (hV : 0 < V) (hV8 : V ≤ 8)
    (B : ∀ w, 1 ≤ w → w ≤ V → MBodyB V rodata prog t w len)
    (mi mo off c : Nat) (input : Int → BitVec 64) (S0 : State (BitVec 64)) (hmi : mi < 8) (hmo : mo < 8)
    (ha7 : 0 < mi ||| mo) (hb : 80 * (off + c) ≤ 2 ^ 54) :
    ∀ f j (S : State (BitVec 64)), c - j ≤ f → j < c → MidB mi mo off c input S0 S j 7 →
      MidB mi mo off c input S0 ((isaChB V ch ch8).run rodata prog (stepsB ch (ch8 8) len f (c - j)) S) c (t + 18) := by
  intro f
  induction f with
  | zero => intro j S h1 h2; omega
  | succ f ih =>
    intro j S hf hj hM
    obtain ⟨b1, b2, b3⟩ := hch.bounds hV (min (c - j) 8) (by omega)
    have hbt := batchB hp hch hch8 hV hV8 (ch (min (c - j) 8)) (B _ b1 b3) mi mo off c input S0 S j hmi hmo ha7 hb hM hj rfl
    have hst : stepsB ch (ch8 8) len (f + 1) (c - j) = bStepsB (ch8 8) (c - j) len (ch (min (c - j) 8)) +
        stepsB ch (ch8 8) len f (c - j - ch (min (c - j) 8)) := by
      show (if c - j = 0 then 0 else _) = _
      rw [if_neg (by omega)]
    rw [hst, Isa.run_add]
    by_cases hz : c - j - ch (min (c - j) 8) = 0
    · rw [if_pos hz, show j + ch (min (c - j) 8) = c by omega] at hbt
      rw [hz, stepsB_zero]
      exact hbt
    · rw [if_neg hz] at hbt
      rw [show c - j - ch (min (c - j) 8) = c - (j + ch (min (c - j) 8)) by omega]
      exact ih (j + ch (min (c - j) 8)) _ (by omega) (by omega) hbt

set_option maxRecDepth 100000 in
set_option maxHeartbeats 40000000 in
/-- **A keccak320 RVV kernel at misaligned buffers** (`mi ||| mo ≠ 0`) **under any legal choices**, from its batch
bodies for every `vl`: `8 + stepsB ch (ch8 8) len c c` steps halt without a model fault and without a tail
call, keep the output bytes before the output buffer and leave every node's digest in the output bytes. -/
theorem allB (hp : MProgB prog t) (hf : MFrameB prog t) (hch : LegalVl V ch) (hch8 : LegalVl8 V ch8) (hV : 0 < V)
    (hV8 : V ≤ 8) (B : ∀ w, 1 ≤ w → w ≤ V → MBodyB V rodata prog t w len)
    (mi mo off c : Nat) (input : Int → BitVec 64) (S : State (BitVec 64)) (hmi : mi < 8) (hmo : mo < 8)
    (ha7 : 0 < mi ||| mo) (hE : LibRvU.EntryRU mi mo off c input S) (hpc : S.pc = 1) (hb : 80 * (off + c) ≤ 2 ^ 54) :
    K320.Library.Outcome (LibRvU.EntryRvU mi mo) (DigestB mi mo) [] off c input S
      ((isaChB V ch ch8).run rodata prog (8 + stepsB ch (ch8 8) len c c) S) := by
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    obtain ⟨⟨g, k, z, cf, nf, vf, vl, d⟩, ⟨he, hh, ht⟩, ha2, hsp, ha1, ha0, hin⟩ := hE
    have hc0 : CtlV S := ⟨g, k, z, cf, nf, vf, d, he, hh, ht⟩
    have s0 : StV ((isaChB V ch ch8).run rodata prog 0 S) 1 S.vl (fun r => S.getGD r) S.mem := ⟨hc0, hpc, rfl, fun _ _ => rfl, rfl⟩
    have s1 := stepB s0 (by rw [hf.p1]; rfl) (fun T hT => StV.brz (n := 0) (S := T) hT .eq 12 (t + 19) ((0 : Nat) : Int) hf.p1
      (by decide) (by decide) ha2 (num_wf _ (by omega) (by omega)))
    rw [if_pos (by rfl)] at s1
    generalize hT : (isaChB V ch ch8).run rodata prog (0 + 1) S = T at s1
    have e : (isaChB V ch ch8).run rodata prog 2 S = { T with halted := true } := by
      rw [show 2 = (0 + 1) + 1 from rfl, Isa.run_add, hT, run_oneB V ch ch8 rodata prog T s1.ctl.halted,
        show prog.getD T.pc .nop = .ret by rw [s1.pc]; exact hf.q19, Riscv.execChB_not_e8 V ch ch8 rodata _ _ rfl,
        Riscv.execCh_not_vset V ch rodata _ _ rfl, Riscv.exec_ret_eq V rodata T s1.ctl.halted]
    rw [show 8 + stepsB ch (ch8 8) len 0 0 = 2 + 6 by rw [stepsB_zero], Isa.run_add, e, Isa.run_halted _ _ _ _ _ rfl]
    refine ⟨rfl, s1.ctl.2.2.2.2.2.2.2.1, fun q _ => by show T.mem rOutput q = _; rw [s1.mem],
      Or.inl ⟨s1.ctl.2.2.2.2.2.2.2.2.2, fun n hn => absurd hn (Nat.not_lt_zero _)⟩⟩
  · have hM := entryB (V := V) (ch := ch) (ch8 := ch8) (rodata := rodata) hf mi mo off c input S hmi hmo hE hpc hc hb
    have hL := loopB hp hch hch8 hV hV8 B mi mo off c input S hmi hmo ha7 hb c 0 _ (by omega) hc hM
    have hX := exitB (V := V) (ch := ch) (ch8 := ch8) (rodata := rodata) hf mi mo off c input S _ c hL
    rw [show 8 + stepsB ch (ch8 8) len c c = 6 + stepsB ch (ch8 8) len c (c - 0) + 2 by simp; omega, Isa.run_add, Isa.run_add]
    obtain ⟨hh, he, ht, hm⟩ := hX
    refine ⟨hh, he, LibRvU.words_of_bytes mo off S _ (fun b hb' => ?_), Or.inl ⟨ht, fun n hn => ?_⟩⟩
    · show byteAt (((isaChB V ch ch8).run rodata prog 2 _).mem rOutput) b = _
      rw [hm]; exact hL.pre b hb'
    · intro t' ht'
      show byteAt (((isaChB V ch ch8).run rodata prog 2 _).mem rOutput) _ = _
      rw [hm]; exact hL.dig n hn t' ht'

end loop

/-! ## In the library (any `vl` at the call) -/

/-- What a keccak320 RVV kernel's all-count proof at byte offsets `mi`, `mo` provides under the choices `ch`, `ch8`
(the analogue of `K320.LibRvU.NormThmRvUCh` for `isaChB`). -/
def NormThmRvUChB (V mi mo : Nat) (ch : Nat → Nat) (ch8 : Nat → Nat → Nat) (rodata : Array (BitVec 64))
    (prog : Array Riscv.Instr) (entry : Nat) (steps : Nat → Nat → Nat) : Prop :=
  ∀ (off count : Nat) (input : Int → BitVec 64) (S : State (BitVec 64)),
    LibRvU.EntryRU mi mo off count input S → 80 * (off + count) ≤ 2 ^ 54 → S.pc = entry →
    K320.Library.Outcome (LibRvU.EntryRvU mi mo) (DigestB mi mo) [] off count input S
      ((isaChB V ch ch8).run rodata prog (steps off count) S)

/-- **A RISC-V kernel of the misaligned keccak320 library under the choices `ch`, `ch8`** (the analogue of
`K320.LibRvU.mkKernelRvUCh` for `isaChB`, with `Riscv.run_ovr_ann_chB`). -/
def mkKernelRvUChB (V mi mo : Nat) (ch : Nat → Nat) (ch8 : Nat → Nat → Nat) (name : String) (rank : Nat)
    (rodata : Array (BitVec 64)) (prog : Array Riscv.Instr) (entry : Nat) (steps : Nat → Nat → Nat) (ann : Nat → Dom)
    (hann : Riscv.AnnOk prog ann) (hentry : ann entry = Dom.all)
    (h : NormThmRvUChB V mi mo ch ch8 rodata prog entry steps) :
    K320.Library.KernelThm (isaChB V ch ch8) (LibRvU.EntryRvU mi mo) (DigestB mi mo) where
  name := name
  rank := rank
  targets := []
  rodata := rodata
  prog := prog
  entry := entry
  steps := steps
  thm := fun off count input S hS => by
    obtain ⟨hE, hb⟩ := hS
    have h0 := h off count input { normCtl S with pc := entry } (hE.with_pc entry) hb rfl
    obtain ⟨c', hc'⟩ := Riscv.run_ovr_ann_chB V ch ch8 rodata prog ann hann (steps off count) { normCtl S with pc := entry }
      (Ctl.of { S with pc := entry }) h0.2.1
    have hS1 : ovr (ann ({ normCtl S with pc := entry } : State (BitVec 64)).pc) (Ctl.of { S with pc := entry })
        { normCtl S with pc := entry } = { S with pc := entry } := by
      show ovr (ann entry) _ (normCtl { S with pc := entry }) = _
      rw [hentry, ovr_normCtl]
    rw [hS1] at hc'
    rw [hc']
    exact LibRvU.outcome_ovr_u mi mo off count input _ _ _ _ _ rfl h0

end Keccaktree.Kernels.K320.RvvCommonUB
