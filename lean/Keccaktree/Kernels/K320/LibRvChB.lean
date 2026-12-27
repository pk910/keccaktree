import Keccaktree.Asm.RiscvChoiceB
import Keccaktree.Asm.K320.Library
import Keccaktree.Kernels.K320.Rv64X1.Program
import Keccaktree.Kernels.K320.ZbbX1.Program
/-!
# Kernels without e8 instructions under `Riscv.isaChB`

`Riscv.isaChB V ch ch8` differs from `Riscv.isaCh V ch` only at `vsetvli … e8`, `vle8`, `vse8`
(`Riscv.run_chB_no_e8`).  A kernel theorem under `isaCh V ch` of a program without these instructions is
therefore one under `isaChB V ch ch8` for every `ch8` (`liftChB`).  The scalar keccak320 twins contain none
(`rv64_noE8`, `zbb_noE8`, checked instruction by instruction).
-/
namespace Keccaktree.Kernels.K320.LibRvChB
open Keccaktree.Asm Keccaktree.Asm.X86

theorem noE8_of_all (prog : Array Riscv.Instr) (h : prog.toList.all (fun i => !i.isE8) = true) :
    ∀ p, (prog.getD p .nop).isE8 = false := by
  intro p
  unfold Array.getD
  split
  · rename_i hp
    have hm : prog[p] ∈ prog.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hp)
    have := List.all_eq_true.mp h _ hm
    simpa using this
  · rfl

/-- A kernel theorem under `isaCh V ch` of a program without e8 instructions holds under `isaChB V ch ch8`. -/
def liftChB {V : Nat} {ch : Nat → Nat} (ch8 : Nat → Nat → Nat)
    {EntryAt : String → Nat → Nat → (Int → BitVec 64) → State (BitVec 64) → Prop}
    {Digest : (Int → BitVec 64) → State (BitVec 64) → Nat → Prop}
    (K : K320.Library.KernelThm (Riscv.isaCh V ch) EntryAt Digest) (h : ∀ p, (K.prog.getD p .nop).isE8 = false) :
    K320.Library.KernelThm (Riscv.isaChB V ch ch8) EntryAt Digest where
  name := K.name
  rank := K.rank
  targets := K.targets
  rodata := K.rodata
  prog := K.prog
  entry := K.entry
  steps := K.steps
  thm := fun off count input S hS => by
    rw [Riscv.run_chB_no_e8 V ch ch8 K.rodata K.prog h]
    exact K.thm off count input S hS

set_option maxRecDepth 100000 in
theorem rv64_noE8 : ∀ p, (K320.Rv64X1.prog.getD p .nop).isE8 = false := noE8_of_all _ (by decide +kernel)
set_option maxRecDepth 100000 in
theorem zbb_noE8 : ∀ p, (K320.ZbbX1.prog.getD p .nop).isE8 = false := noE8_of_all _ (by decide +kernel)

end Keccaktree.Kernels.K320.LibRvChB
