import Keccaktree.Asm.RiscvChoiceB
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
/-!
# `Riscv.isaChB`: control override and successors (a run from any vector length)

The analogues for `execChB` / `isaChB V ch ch8` (`Asm/RiscvChoiceB.lean`) of `exec_ovr`, `exec_pc`
(`Asm/RiscvEntryCtl.lean`) and of `execCh_ovr`, `ch_run_err`, `run_ovr_ann_ch` (`Asm/RiscvChoice.lean`):
`execChB_ovr`, `execChB_pc`, `chB_run_err`, `run_ovr_ann_chB`; and of `run_ch_of_pathOk`,
`SliceCert.run_ch`: `run_chB_of_pathOk`, `SliceCert.run_chB`.  With them a kernel theorem proved from the
normalised control state gives the theorem from any `vl` at the call, as `mkKernelRvCh` does for `isaCh`.
-/
namespace Keccaktree.Asm.Riscv
open Keccaktree.Asm
open Keccaktree.Asm.X86 (State Dom Ctl ovr ovr_v ovr_g ovr_gd ovr_mem ovr_pc ovr_depth ovr_err ovr_halted
  ovr_tail getV_ovr getGD_ovr loadWords_ovr read_ovr fail_ovr)
open Keccaktree.Asm.Arm (withAddr addr gx setX)
open LaneOps

variable {α : Type} [LaneOps α]

theorem execChB_ovr (V : Nat) (ch : Nat → Nat) (ch8 : Nat → Nat → Nat) (rodata : Array (BitVec 64)) (D : Dom) (c : Ctl)
    (i : Instr) (s : State α) (hok : ctlOk D i = true) (hh : s.halted = false)
    (he : (execChB V ch ch8 rodata i s).err = false) :
    execChB V ch ch8 rodata i (ovr D c s) = ovr (ctlAfter D i) c (execChB V ch ch8 rodata i s) := by
  cases hE : i.isE8
  · rw [execChB_not_e8 V ch ch8 rodata i _ hE] at he ⊢
    rw [execChB_not_e8 V ch ch8 rodata i _ hE]
    exact execCh_ovr V ch rodata D c i s hok hh he
  · cases i <;> simp [Instr.isE8] at hE
    case vsetvlie8 d a lmul =>
      obtain ⟨zf, cf, nf', vf, vl, k⟩ := D
      simp only [execChB, ovr_halted, hh, Bool.false_eq_true, ↓reduceIte, ctlAfter] at he ⊢
      have e : getR (ovr ⟨zf, cf, nf', vf, vl, k⟩ c s) a = getR s a := rfl
      rw [e]
      split
      · simp only [setR]; split <;> rfl
      · rename_i h; simp [h, State.fail] at he
    case vle8 d b =>
      obtain ⟨zf, cf, nf', vf, vl, k⟩ := D
      simp only [ctlOk, isVec, Bool.true_and, Bool.not_eq_true'] at hok
      subst hok
      have e1 : (ovr ⟨zf, cf, nf', vf, false, k⟩ c s).vl = s.vl := rfl
      by_cases h8 : s.vl % 8 = 0
      · rw [execChB_vle8_words V ch ch8 rodata d b _ h8] at he ⊢
        rw [execChB_vle8_words V ch ch8 rodata d b _ (by rw [e1]; exact h8)]
        exact exec_ovr V rodata _ c _ s rfl hh he
      · simp only [execChB, ovr_halted, hh, Bool.false_eq_true, ↓reduceIte, ctlAfter, withAddr, addr, gx, getGD_ovr,
          fail_ovr, e1, h8] at he ⊢
        split
        · rename_i a _
          simp only [loadBytes_ovr, groupWord_ovr]
          split
          · rcases loadBytes rodata s a (s.vl / 8 + 1) with _ | ws
            · rfl
            · show next (setGroup V (ovr _ c s) d _ (s.vl / 8 + 1)) = _
              rw [setGroup_ovr]; rfl
          · rfl
        · rfl
    case vse8 src b =>
      obtain ⟨zf, cf, nf', vf, vl, k⟩ := D
      simp only [ctlOk, isVec, Bool.true_and, Bool.not_eq_true'] at hok
      subst hok
      have e1 : (ovr ⟨zf, cf, nf', vf, false, k⟩ c s).vl = s.vl := rfl
      by_cases h8 : s.vl % 8 = 0
      · rw [execChB_vse8_words V ch ch8 rodata src b _ h8] at he ⊢
        rw [execChB_vse8_words V ch ch8 rodata src b _ (by rw [e1]; exact h8)]
        exact exec_ovr V rodata _ c _ s rfl hh he
      · simp only [execChB, ovr_halted, hh, Bool.false_eq_true, ↓reduceIte, ctlAfter, withAddr, addr, gx, getGD_ovr,
          fail_ovr, e1, h8] at he ⊢
        split
        · rename_i a _
          simp only [loadBytes_ovr, groupWord_ovr, storeBytes_ovr]
          split
          · rcases loadBytes rodata s ⟨a.region, a.off + 8 * ((s.vl / 8 : Nat) : Int)⟩ 1 with _ | l
            · rfl
            · rcases l with _ | ⟨m, _ | ⟨m2, l⟩⟩
              · rfl
              · simp only [Option.map_some, List.map_cons, List.map_nil]
                rcases (storeBytes rodata s a (partWords (s.vl / 8) (s.vl % 8) m (fun j => groupWord V s src j))
                  (s.vl / 8 + 1)) with _ | s' <;> rfl
              · rfl
          · rfl
        · rfl

theorem execChB_pc (V : Nat) (ch : Nat → Nat) (ch8 : Nat → Nat → Nat) (rodata : Array (BitVec 64)) (i : Instr)
    (s : State α) (hh : s.halted = false) (he : (execChB V ch ch8 rodata i s).err = false) :
    ((execChB V ch ch8 rodata i s).halted = false ∧ (execChB V ch ch8 rodata i s).pc ∈ succs s.pc i) ∨
    ((execChB V ch ch8 rodata i s).halted = true ∧ (execChB V ch ch8 rodata i s).pc = s.pc ∧ ∀ D, ctlAfter D i = D) := by
  cases hE : i.isE8
  · rw [execChB_not_e8 V ch ch8 rodata i _ hE] at he ⊢
    unfold execCh at he ⊢
    exact exec_pc _ rodata i s hh he
  · cases i <;> simp [Instr.isE8] at hE
    case vsetvlie8 d a lmul =>
      simp only [execChB, hh, Bool.false_eq_true, ↓reduceIte] at he ⊢
      split
      · left; refine ⟨?_, ?_⟩
        · show (setR s d _).halted = false
          unfold setR; split <;> exact hh
        · show (setR s d _).pc + 1 ∈ succs s.pc _
          have : ∀ x : α, (setR s d x).pc = s.pc := by intro x; unfold setR; split <;> rfl
          simp [succs, this]
      · rename_i h; simp [h, State.fail] at he
    case vle8 d b =>
      by_cases h8 : s.vl % 8 = 0
      · rw [execChB_vle8_words V ch ch8 rodata d b _ h8] at he ⊢
        exact exec_pc V rodata _ s hh he
      · simp only [execChB, hh, Bool.false_eq_true, ↓reduceIte, h8, withAddr] at he ⊢
        rcases ha : addr s b 0 with _ | a
        · simp [ha, State.fail] at he
        · simp only [ha] at he ⊢
          split
          · rcases hl : loadBytes rodata s a (s.vl / 8 + 1) with _ | ws
            · simp [hl, State.fail] at he
            · simp only [hl]
              left; exact ⟨by simp [next, hh], by simp [succs, next]⟩
          · rename_i h1; simp [h1, State.fail] at he
    case vse8 src b =>
      by_cases h8 : s.vl % 8 = 0
      · rw [execChB_vse8_words V ch ch8 rodata src b _ h8] at he ⊢
        exact exec_pc V rodata _ s hh he
      · simp only [execChB, hh, Bool.false_eq_true, ↓reduceIte, h8, withAddr] at he ⊢
        rcases ha : addr s b 0 with _ | a
        · simp [ha, State.fail] at he
        · simp only [ha] at he ⊢
          split
          · generalize hl : loadBytes rodata s _ 1 = L at he ⊢
            rcases L with _ | l
            · simp [State.fail] at he
            · rcases l with _ | ⟨m, _ | ⟨m2, l⟩⟩
              · simp [State.fail] at he
              · dsimp only at he ⊢
                rcases hst : storeBytes rodata s a (partWords (s.vl / 8) (s.vl % 8) m (fun j => groupWord V s src j))
                  (s.vl / 8 + 1) with _ | s'
                · simp [hst, State.fail] at he
                · simp only [hst]
                  obtain ⟨h1, h2⟩ := storeBytes_some _ _ _ _ _ _ hst
                  left; exact ⟨by simp [next, h1, hh], by simp [succs, next, h2]⟩
              · simp [State.fail] at he
          · rename_i h1; simp [h1, State.fail] at he

theorem chB_run_err (V : Nat) (ch : Nat → Nat) (ch8 : Nat → Nat → Nat) (rodata : Array (BitVec 64)) (prog : Array Instr) :
    ∀ (n : Nat) (s : State α), s.err = true → ((isaChB V ch ch8).run rodata prog n s).err = true
  | 0, s, h => h
  | n + 1, s, h => by
    simp only [Isa.run]
    split
    · exact h
    · exact chB_run_err V ch ch8 rodata prog n _ (err_execChB V ch ch8 rodata _ s h)

/-- **A run from any vector length**, under any choices (`e64` and `e8`). -/
theorem run_ovr_ann_chB (V : Nat) (ch : Nat → Nat) (ch8 : Nat → Nat → Nat) (rodata : Array (BitVec 64))
    (prog : Array Instr) (ann : Nat → Dom) (hann : AnnOk prog ann) :
    ∀ (n : Nat) (s : State α) (c : Ctl), ((isaChB V ch ch8).run rodata prog n s).err = false →
      ∃ c' : Ctl, (isaChB V ch ch8).run rodata prog n (ovr (ann s.pc) c s) =
        ovr (ann ((isaChB V ch ch8).run rodata prog n s).pc) c' ((isaChB V ch ch8).run rodata prog n s)
  | 0, s, c, _ => ⟨c, rfl⟩
  | n + 1, s, c, he => by
    cases hh : s.halted
    · have hs : ∀ t : State α, t.halted = false → (isaChB V ch ch8).run rodata prog (n + 1) t =
          (isaChB V ch ch8).run rodata prog n (execChB V ch ch8 rodata (prog.getD t.pc .nop) t) := by
        intro t ht; show (if t.halted then t else _) = _; rw [ht]; rfl
      rw [hs s hh] at he ⊢
      rw [hs _ (by rw [ovr_halted]; exact hh), ovr_pc]
      have he1 : (execChB V ch ch8 rodata (prog.getD s.pc .nop) s).err = false := by
        cases hc : (execChB V ch ch8 rodata (prog.getD s.pc .nop) s).err
        · rfl
        · rw [chB_run_err V ch ch8 rodata prog n _ hc] at he; exact absurd he (by decide)
      obtain ⟨hok, hsucc⟩ := hann s.pc
      rw [execChB_ovr V ch ch8 rodata _ c _ s hok hh he1]
      rcases execChB_pc V ch ch8 rodata _ s hh he1 with ⟨hh', hq⟩ | ⟨hh', hpc, hD⟩
      · obtain ⟨c1, hc1⟩ := Arm.ovr_mono _ _ (hsucc _ hq) c (execChB V ch ch8 rodata (prog.getD s.pc .nop) s)
        rw [hc1]
        exact run_ovr_ann_chB V ch ch8 rodata prog ann hann n _ c1 he
      · have hh2 : (execChB V ch ch8 rodata (prog.getD s.pc .nop) s).halted = true := hh'
        have hpc2 : (execChB V ch ch8 rodata (prog.getD s.pc .nop) s).pc = s.pc := hpc
        rw [hD, Isa.run_halted _ _ _ _ _ (by rw [ovr_halted]; exact hh2), Isa.run_halted _ _ _ _ _ hh2, hpc2]
        exact ⟨c, rfl⟩
    · rw [Isa.run_halted _ _ _ _ _ (by rw [ovr_halted]; exact hh), Isa.run_halted _ _ _ _ _ hh]
      exact ⟨c, rfl⟩

end Keccaktree.Asm.Riscv

namespace Keccaktree.Asm.Riscv
open Keccaktree.Asm
open Keccaktree.Asm.X86 hiding gx setX withX next

theorem Instr.isE8_of_usesVlmax (i : Instr) (h : i.usesVlmax = false) : i.isE8 = false := by
  cases i <;> simp_all [Instr.usesVlmax, Instr.isE8]

/-- A recorded path of `isa V` without `vsetvli` and without byte-vector instructions, followed by a
concrete state, is the same run in `isaChB` (the analogue of `run_ch_of_pathOk`). -/
theorem run_chB_of_pathOk (V : Nat) (ch : Nat → Nat) (ch8 : Nat → Nat → Nat) (rodata : Array (BitVec 64))
    (prog : Array Instr) (idx : List Nat) (env : Nat → BitVec 64) (t : State E)
    (h : (isa V).pathOk rodata prog idx t = true)
    (hv : idx.all (fun p => !(prog.getD p .nop).usesVlmax) = true) :
    (isaChB V ch ch8).run rodata prog idx.length (mapState (E.eval env) t) =
      (isa V).run rodata prog idx.length (mapState (E.eval env) t) := by
  induction idx generalizing t with
  | nil => rfl
  | cons i rest ih =>
    simp only [Isa.pathOk, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
    obtain ⟨⟨⟨he, hh⟩, hpc⟩, hrest⟩ := h
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hv
    show (if (mapState (E.eval env) t).halted then _ else (isaChB V ch ch8).run rodata prog rest.length
        (execChB V ch ch8 rodata (prog.getD (mapState (E.eval env) t).pc .nop) (mapState (E.eval env) t))) =
      (if (mapState (E.eval env) t).halted then _ else (isa V).run rodata prog rest.length
        (exec V rodata (prog.getD (mapState (E.eval env) t).pc .nop) (mapState (E.eval env) t)))
    simp only [halted_map, hh, Bool.false_eq_true, ↓reduceIte, pc_map, hpc]
    rw [execChB_not_e8 V ch ch8 rodata _ _ (Instr.isE8_of_usesVlmax _ hv.1), execCh_not_vset V ch rodata _ _ hv.1,
      exec_map (E.eval_isHom env) V rodata _ t ((isa V).pathOk_err rodata prog rest _ hrest)]
    exact ih _ hrest hv.2

end Keccaktree.Asm.Riscv

namespace Keccaktree.Asm
open Keccaktree.Asm.X86

/-- **A certified slice without `vsetvli` and byte-vector instructions runs the same in `isaChB`**, at every
relocated position (the analogue of `SliceCert.run_ch`). -/
theorem SliceCert.run_chB {V : Nat} (ch : Nat → Nat) (ch8 : Nat → Nat → Nat) {rodata : Array (BitVec 64)}
    {prog : Array Riscv.Instr} {B : Int} (C : SliceCert (Riscv.isa V) (Riscv.isaReloc V) rodata prog B)
    (hv : C.idx.all (fun p => !(prog.getD p .nop).usesVlmax) = true) (ρ : Reloc) (hρ : ρ.ok) (hw : ρ.within B)
    (S : State (BitVec 64)) (hc : relocState ρ (cutOf C.ctl C.sc) = cutOf C.ctl S) (hs : SliceCert.Ok S) :
    (Riscv.isaChB V ch ch8).run rodata prog C.idx.length S = (Riscv.isa V).run rodata prog C.idx.length S := by
  have hok := C.dec_ok ρ hρ hw
  have hpath := pathOk_reloc (Riscv.isaReloc V) ρ hρ rodata prog C.idx C.cut C.path hok
  have he : mapState (E.eval (envOf S)) (relocState ρ C.cut) = S := by
    show mapState (E.eval (envOf S)) (relocState ρ (cutOf C.ctl C.sc)) = S
    rw [hc]; exact eval_cutOf C.ctl S hs
  have := Riscv.run_chB_of_pathOk V ch ch8 rodata prog C.idx (envOf S) _ hpath hv
  rw [he] at this
  exact this

end Keccaktree.Asm
