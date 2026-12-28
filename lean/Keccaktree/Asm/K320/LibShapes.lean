import Keccaktree.Asm.K320.LibTable
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
/-!
# The keccak320 AArch64 kernel table as shipped (eight kernels)

As `Asm/LibShapes.lean` (`armShape2`) for the keccak320 twins: `K320.LibTable.armShape` is the
six-kernel graph of the first proofs; the library as shipped also has sha3_x3u (tail calls to sha3_x2
and scalar_x1) and sha3_x3s (tail call to scalar_x1).  The shape is read off the `tailcall`
instructions of the twins' programs (`Kernels/K320/<Ns>/Program.lean`).  `K320/LibTable.lean`
itself is unchanged.
-/
namespace Keccaktree.Asm.K320.LibTable
open Keccaktree.Asm Keccaktree.Asm.X86 Keccaktree.Asm.K320.LibX86 Keccaktree.Asm.K320.Library

/-- The keccak320 AArch64 kernels of main. -/
def armShape2 : List (String × Nat × List String) := [
  (sym "scalar_x1", 0, []),
  (sym "sha3_x2", 0, []),
  (sym "neon_x2", 0, []),
  (sym "sha3_x3", 1, [sym "scalar_x1"]),
  (sym "sha3_x3r", 1, [sym "sha3_x2"]),
  (sym "neon_x3", 1, [sym "scalar_x1"]),
  (sym "sha3_x3u", 1, [sym "sha3_x2", sym "scalar_x1"]),
  (sym "sha3_x3s", 1, [sym "scalar_x1"])]

theorem armShape2_ok : shapeOk armShape2 = true := by decide

/-- **The keccak320 AArch64 library of main.** -/
theorem lib_arm_2 (T : Table Arm.isa EntryArm Digest) (hT : T.shape = armShape2) :
    ∀ K ∈ T, ∀ (off count : Nat) (input : Int → BitVec 64) (S : State (BitVec 64)),
      EntryArm K.name off count input S → LibOk T K off count input S :=
  lib_of_shape T armShape2 hT armShape2_ok

end Keccaktree.Asm.K320.LibTable
