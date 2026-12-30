import Keccaktree.Asm.X86AnnWin
import Keccaktree.Asm.X86AliasIsaWin
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
/-!
# Win64 annotated kernels in place: the control half

The Win64 kernels with a longer entry prefix or with masks enter the separate-region library through
`LibWin64.mkKernelAnn` (`Asm/X86AnnWin.lean`: `m0` set-up instructions, then the annotation
`annIvW (entry + m0) e1 lo hi Din Dom1`).  The in-place library needs, besides the kernel's
`AccessThm`, the same fact as a `CtlThm` of `X86.alIsa` (`LibAliasGen`): `ctlThm_annJ`, from
`run_ovr_prefix_ann` at every step count.  Then **`mkKernelAnnAl`** (the arguments of `mkKernelAnn`
and the access theorem) is a kernel of the in-place Win64 library
(`KernelThm X86.isaAl EntryAlWin Digest`, through `LibAliasW.mkKernelAlOf`).
The Win64 analogue of `Asm/X86AnnAl.lean` (hand-written: the control theorem has the set-up prefix).
-/
namespace Keccaktree.Asm.LibAliasW
open Keccaktree.Asm Keccaktree.Asm.X86 Keccaktree.Asm.LibWin64 Keccaktree.Asm.LibAliasGen

/-- **The control theorem of an annotated Win64 kernel** (from the `prefixOk0` / `annJOkW` certificates). -/
theorem ctlThm_annJ (rodata : Array (BitVec 64)) (prog : Array Instr) (entry : Nat) (steps : Nat → Nat → Nat)
    (bhi m0 e1 lo hi : Nat) (Din : Dom) (hpre : prefixOk0 prog entry 1048576 m0 = true)
    (hann : annJOkW prog bhi (entry + m0) e1 lo hi Din Dom1 = true) (he1 : entry + m0 < e1) :
    CtlThm X86.alIsa Entry rodata prog entry steps := by
  have hbe : bhi ≤ entry + m0 := by
    have h' := hann
    simp only [annJOkW, Bool.and_eq_true, decide_eq_true_eq] at h'; exact h'.1.2
  intro off count input S hE hb hpc herr k hk
  have hek : (X86.isa.run rodata prog k (normCtl S)).err = false :=
    x86_run_err_add rodata prog k (steps off count - k) _
      (by rw [show k + (steps off count - k) = steps off count by omega]; exact herr)
  obtain ⟨D, c', h⟩ := run_ovr_prefix_ann rodata prog bhi m0 (annIvW (entry + m0) e1 lo hi Din Dom1)
    (annJOkW_sound prog bhi (entry + m0) e1 lo hi Din Dom1 hann) entry hpre hbe
    (LibWin64.annIvW_entry _ _ _ _ _ _ he1) (normCtl S) (Ctl.of S) hpc hE.ok.2.1 hE.rsp hE.ctrl.2.2.2.2.2.2.2 k hek
  rw [ovr_normCtl] at h
  exact ⟨D, c', h, rfl⟩

/-- **An annotated Win64 x86 kernel of the in-place library**: the arguments of `mkKernelAnn` and the
kernel's access theorem. -/
def mkKernelAnnAl (name : String) (rank : Nat) (targets : List String) (rodata : Array (BitVec 64))
    (prog : Array Instr) (entry : Nat) (steps : Nat → Nat → Nat) (bhi m0 e1 lo hi : Nat) (Din : Dom)
    (hpre : prefixOk0 prog entry 1048576 m0 = true)
    (hann : annJOkW prog bhi (entry + m0) e1 lo hi Din Dom1 = true) (he1 : entry + m0 < e1)
    (h : NormThm rodata prog entry steps targets) (ha : AccessThm rodata prog entry steps) :
    Library.KernelThm X86.isaAl EntryAlWin Digest :=
  mkKernelAlOf (mkKernelAnn name rank targets rodata prog entry steps bhi m0 e1 lo hi Din hpre hann he1 h) ha
    (ctlThm_annJ rodata prog entry steps bhi m0 e1 lo hi Din hpre hann he1)

end Keccaktree.Asm.LibAliasW
