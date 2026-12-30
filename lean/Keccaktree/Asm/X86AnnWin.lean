import Keccaktree.Asm.X86Ann
import Keccaktree.Asm.LibWin64
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
/-!
# Win64 kernels: control components left behind by a caller, with an entry *prefix*

The Win64 analogue of `LibX86.mkKernelAnn` (`Asm/X86Ann.lean`), for `LibWin64.EntryWin`.  The Win64
frames save `xmm6`–`xmm15`, `rsi`, `rdi` (`vmovdqu`/`mov` stores) before the first compare, which
`prefixOk` (push / mov / sub rsp / and rsp only) does not accept, and `sub rsp, imm` with dirty
flags is not `ctlOk` (the annotation does not know that `rsp` is a pointer).  So the run from any
control state is in two parts:

* the first `m0` instructions are frame set-up instructions in the sense of `prefixOk`
  (`prefixOk0`: `prefixOk` without the final compare; `run_ovr_prefix0` from `prefix_step`);
* from there the annotation of `X86Ann.lean` with `Dom.all` on the rest of the straight-line entry
  prefix `[e0, e1)` (register saves and argument moves up to and including the first compare: no
  instruction there may read a dirty component, which `ctlOk Dom.all` checks), `Din` on the batch
  subroutine `[lo, hi)` and `Dout` elsewhere (`annIvW`, `annJOkW`; with `e1 = e0 + 1` this is `annIv`).

`run_ovr_prefix_ann` puts the two together at every step count.  Proof infrastructure only (new
file; `EntryCtl.lean` and `X86Ann.lean` are untouched).
-/
namespace Keccaktree.Asm.X86
open Keccaktree.Asm
open LaneOps

/-- `Dom.all` on the entry prefix `[e0, e1)`, `Din` on `[lo, hi)`, `Dout` elsewhere. -/
def annIvW (e0 e1 lo hi : Nat) (Din Dout : Dom) (p : Nat) : Dom :=
  if e0 ≤ p ∧ p < e1 then Dom.all else if lo ≤ p ∧ p < hi then Din else Dout

/-- The kernel-checkable form of `AnnOkJ (annIvW …)`. -/
def annJOkW (prog : Array Instr) (bhi e0 e1 lo hi : Nat) (Din Dout : Dom) : Bool :=
  Dout.le Dout && decide (bhi ≤ e0) &&
  (List.range (max prog.size (max hi (max bhi e1)))).all fun p =>
    depthOkAt bhi p (prog.getD p .nop) &&
    annOkAtJ (annIvW e0 e1 lo hi Din Dout) bhi p (prog.getD p .nop) [Dom.all, Din, Dout]

theorem annJOkW_sound (prog : Array Instr) (bhi e0 e1 lo hi : Nat) (Din Dout : Dom)
    (h : annJOkW prog bhi e0 e1 lo hi Din Dout = true) : AnnOkJ prog bhi (annIvW e0 e1 lo hi Din Dout) := by
  simp only [annJOkW, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hrefl, -⟩, hall⟩ := h
  intro p
  by_cases hp : p < max prog.size (max hi (max bhi e1))
  · have := List.all_eq_true.mp hall p (List.mem_range.mpr hp)
    simp only [Bool.and_eq_true, annOkAtJ] at this
    obtain ⟨hd, hok, hs⟩ := this
    refine ⟨hd, hok, ?_⟩
    revert hs
    cases hsx : succsX p (prog.getD p .nop) with
    | some l => intro hs q hq; exact List.all_eq_true.mp hs q hq
    | none =>
      intro hs hpb q
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hs
      rcases hs with hs | hs
      · exact absurd hpb hs
      have hq3 : annIvW e0 e1 lo hi Din Dout q = Dom.all ∨ annIvW e0 e1 lo hi Din Dout q = Din ∨
          annIvW e0 e1 lo hi Din Dout q = Dout := by
        unfold annIvW; split
        · exact Or.inl rfl
        · split
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
      have hm : annIvW e0 e1 lo hi Din Dout q ∈ [Dom.all, Din, Dout] := by
        rcases hq3 with e | e | e <;> rw [e] <;> simp
      exact List.all_eq_true.mp hs _ hm
  · have h1 : prog.getD p .nop = .nop := by
      simp only [Array.getD, show ¬ p < prog.size by omega, dite_false]
    have h2 : ∀ q, q ≥ max prog.size (max hi (max bhi e1)) → annIvW e0 e1 lo hi Din Dout q = Dout := by
      intro q hq; unfold annIvW
      rw [if_neg (by omega), if_neg (by omega)]
    rw [h1, h2 p (by omega)]
    refine ⟨?_, rfl, ?_⟩
    · simp only [depthOkAt, succsX, List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq, decide_eq_decide]
      omega
    · simp only [succsX, ctlAfter]
      intro q hq
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      subst hq
      rw [h2 (p + 1) (by omega)]
      exact hrefl

/-! ## A set-up prefix without the final compare, then the annotation -/

/-- `m` frame set-up instructions from `p` keeping `rsp` a representable stack pointer (from offset
`o`): `prefixOk` without its final compare. -/
def prefixOk0 (prog : Array Instr) (p : Nat) (o : Int) : Nat → Bool
  | 0 => true
  | m + 1 =>
    let i := prog.getD p .nop
    prefixInstrOk i && decide (0 ≤ prefixRsp i o ∧ prefixRsp i o < 2 ^ 55) && prefixOk0 prog (p + 1) (prefixRsp i o) m

theorem prefixOk0_le (prog : Array Instr) : ∀ (k m p : Nat) (o : Int), k ≤ m → prefixOk0 prog p o m = true →
    prefixOk0 prog p o k = true
  | 0, _, _, _, _, _ => rfl
  | k + 1, 0, _, _, hk, _ => absurd hk (by omega)
  | k + 1, m + 1, p, o, hk, h => by
    simp only [prefixOk0, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨h.1, prefixOk0_le prog k m (p + 1) _ (by omega) h.2⟩

/-- A set-up instruction keeps the call depth. -/
theorem prefix_depth (rodata : Array (BitVec 64)) (i : Instr) (s : State (BitVec 64)) (hi : prefixInstrOk i = true)
    (hh : s.halted = false) (he : (exec rodata i s).err = false) : (exec rodata i s).depth = s.depth := by
  rw [exec_depthX rodata i s hh he]
  cases i <;> first | rfl | (exact absurd hi (by simp [prefixInstrOk]))

/-- **The set-up prefix from any control state**: the `m` set-up instructions run the same on the
overridden state (any dirty set), and lead to `p + m` at the same call depth. -/
theorem run_ovr_prefix0 (rodata : Array (BitVec 64)) (prog : Array Instr) (D : Dom) (c : Ctl) :
    ∀ (m p : Nat) (o : Int) (s : State (BitVec 64)), prefixOk0 prog p o m = true → s.pc = p → s.halted = false →
    s.getGD 4 = gprWord ⟨rStack, o⟩ → 0 ≤ o ∧ o < 2 ^ 55 → (X86.isa.run rodata prog m s).err = false →
    X86.isa.run rodata prog m (ovr D c s) = ovr D c (X86.isa.run rodata prog m s) ∧
    (X86.isa.run rodata prog m s).pc = p + m ∧ (X86.isa.run rodata prog m s).halted = false ∧
    (X86.isa.run rodata prog m s).depth = s.depth
  | 0, p, o, s, _, hpc, hh, _, _, _ => ⟨rfl, hpc, hh, rfl⟩
  | m + 1, p, o, s, h, hpc, hh, hsp, hwf, he => by
    simp only [prefixOk0, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hi, hwf'⟩, hrest⟩ := h
    rw [x86_run_succ rodata prog m s hh, hpc] at he ⊢
    rw [x86_run_succ rodata prog m _ (by rw [ovr_halted]; exact hh), ovr_pc, hpc]
    have he1 : (exec rodata (prog.getD p .nop) s).err = false := by
      cases hc : (exec rodata (prog.getD p .nop) s).err
      · rfl
      · have := x86_run_err rodata prog m _ hc
        rw [this] at he; exact absurd he (by decide)
    obtain ⟨h1, h2, h3, h4⟩ := prefix_step rodata D c _ s o hi hh hsp hwf hwf' he1
    rw [h1]
    obtain ⟨r1, r2, r3, r4⟩ := run_ovr_prefix0 rodata prog D c m (p + 1) _ _ hrest (by rw [h3, hpc]) h2 h4 hwf' he
    exact ⟨r1, by rw [r2]; omega, r3, r4.trans (prefix_depth rodata _ s hi hh he1)⟩

/-- **A run from any control state: set-up prefix, then annotation.**  From a frame entry `p`
(depth 0, `rsp` at the top of the stack) whose first `m0` instructions are set-up instructions and
whose annotation is `Dom.all` at `p + m0`, every non-failing run of the state with all control
components overridden is the run of the state with some components overridden. -/
theorem run_ovr_prefix_ann (rodata : Array (BitVec 64)) (prog : Array Instr) (bhi m0 : Nat) (ann : Nat → Dom)
    (hann : AnnOkJ prog bhi ann) (p : Nat) (hpre : prefixOk0 prog p 1048576 m0 = true) (hbe : bhi ≤ p + m0)
    (hp : ann (p + m0) = Dom.all) (s : State (BitVec 64)) (c : Ctl) (hpc : s.pc = p) (hh : s.halted = false)
    (hsp : s.getGD 4 = gprWord ⟨rStack, 1048576⟩) (hd : s.depth = 0) (k : Nat)
    (he : (X86.isa.run rodata prog k s).err = false) :
    ∃ (D : Dom) (c' : Ctl), X86.isa.run rodata prog k (ovr Dom.all c s) = ovr D c' (X86.isa.run rodata prog k s) := by
  by_cases hk : k ≤ m0
  · exact ⟨Dom.all, c, (run_ovr_prefix0 rodata prog Dom.all c k p 1048576 s (prefixOk0_le prog k m0 p _ hk hpre) hpc hh hsp
      (by decide) he).1⟩
  · have hkm : m0 + (k - m0) = k := by omega
    have he' : (X86.isa.run rodata prog (m0 + (k - m0)) s).err = false := by rw [hkm]; exact he
    have he0 := x86_run_err_add rodata prog m0 (k - m0) s he'
    obtain ⟨p1, p2, p3, p4⟩ := run_ovr_prefix0 rodata prog Dom.all c m0 p 1048576 s hpre hpc hh hsp (by decide) he0
    have hJ : DepthInv bhi (X86.isa.run rodata prog m0 s) := by
      unfold DepthInv
      rw [if_neg (by rw [p2]; omega), p4]; exact hd
    rw [Isa.run_add] at he'
    obtain ⟨c', hc'⟩ := run_ovr_annJ rodata prog bhi ann hann (k - m0) (X86.isa.run rodata prog m0 s) c hJ he'
    rw [p2, hp] at hc'
    have e1 : ∀ t : State (BitVec 64), X86.isa.run rodata prog k t =
        X86.isa.run rodata prog (k - m0) (X86.isa.run rodata prog m0 t) := by
      intro t; rw [← Isa.run_add, hkm]
    exact ⟨ann (X86.isa.run rodata prog (k - m0) (X86.isa.run rodata prog m0 s)).pc, c', by rw [e1, p1, hc', ← e1]⟩

end Keccaktree.Asm.X86

namespace Keccaktree.Asm.LibWin64
open Keccaktree.Asm Keccaktree.Asm.X86

theorem annIvW_entry (e0 e1 lo hi : Nat) (Din Dout : Dom) (h : e0 < e1) : annIvW e0 e1 lo hi Din Dout e0 = Dom.all := by
  unfold annIvW; rw [if_pos ⟨Nat.le_refl _, h⟩]

/-- **A Win64 x86 kernel of the library** from its normalised all-count theorem: the first `m0`
instructions are frame set-up instructions (`prefixOk0`), and the annotation `Dom.all` on the rest of
the entry prefix `[entry + m0, e1)` (register saves and argument moves up to and including the
first compare), `Din` on the batch subroutine part `[lo, hi)` (after its mask write, for the AVX-512
kernels; empty otherwise), `Dom1` elsewhere is checked by the kernel. -/
def mkKernelAnn (name : String) (rank : Nat) (targets : List String) (rodata : Array (BitVec 64))
    (prog : Array Instr) (entry : Nat) (steps : Nat → Nat → Nat) (bhi m0 e1 lo hi : Nat) (Din : Dom)
    (hpre : prefixOk0 prog entry 1048576 m0 = true)
    (hann : annJOkW prog bhi (entry + m0) e1 lo hi Din Dom1 = true) (he1 : entry + m0 < e1)
    (h : NormThm rodata prog entry steps targets) : Library.KernelThm X86.isa EntryWin Digest where
  name := name
  rank := rank
  targets := targets
  rodata := rodata
  prog := prog
  entry := entry
  steps := steps
  thm := fun off count input S hS => by
    obtain ⟨hE, hb⟩ := hS
    have h0 := h off count input { normCtl S with pc := entry } (hE.with_pc entry) hb rfl
    have hbe : bhi ≤ entry + m0 := by
      have h' := hann
      simp only [annJOkW, Bool.and_eq_true, decide_eq_true_eq] at h'; exact h'.1.2
    obtain ⟨D, c', hc'⟩ := run_ovr_prefix_ann rodata prog bhi m0 (annIvW (entry + m0) e1 lo hi Din Dom1)
      (annJOkW_sound prog bhi (entry + m0) e1 lo hi Din Dom1 hann) entry hpre hbe
      (annIvW_entry _ _ _ _ _ _ he1) (normCtl { S with pc := entry }) (Ctl.of { S with pc := entry }) rfl hE.ok.2.1
      hE.rsp hE.ctrl.2.2.2.2.2.2.2 (steps off count) h0.2.1
    rw [ovr_normCtl] at hc'
    rw [hc']
    exact outcome_ovr targets off count input _ _ _ _ _ rfl h0

end Keccaktree.Asm.LibWin64
