import Keccaktree.Asm.K320.LibShapes
import Keccaktree.Kernels.K320.ScalarX1.InPlaceAll
import Keccaktree.Kernels.K320.Sha3X2.InPlaceAll
import Keccaktree.Kernels.K320.NeonX2.InPlaceAll
import Keccaktree.Kernels.K320.Sha3X3.InPlaceAll
import Keccaktree.Kernels.K320.Sha3X3r.InPlaceAll
import Keccaktree.Kernels.K320.NeonX3.InPlaceAll
import Keccaktree.Kernels.K320.Sha3X3u.InPlaceAll
import Keccaktree.Kernels.K320.Sha3X3s.InPlaceAll
set_option linter.unusedVariables false
/-!
# The in-place keccak320 AArch64 library: all eight kernels, every count, every node, one buffer

As `Kernels/ArmLibInPlace.lean` for the keccak320 twins: the table of the eight in-place theorems
(`kernelAl` of each `K320.<Ns>.InPlaceAll`, in the order of `K320.LibTable.armShape2`).
`lib_inplace_arm_all`: from the in-place AArch64 entry state of any kernel (`K320.LibArmAl.EntryArmAl`:
one buffer, any flags), the library run halts without a model fault with every node's keccak320 digest
in the buffer.
-/
namespace Keccaktree.Kernels.K320.ArmLibInPlace
open Keccaktree.Asm Keccaktree.Asm.X86 Keccaktree.Asm.K320.LibTable

def table : K320.Library.Table Arm.alIsa.isaAl K320.LibArmAl.EntryArmAl K320.LibX86.Digest :=
  [ScalarX1.InPlaceAll.kernelAl, Sha3X2.InPlaceAll.kernelAl, NeonX2.InPlaceAll.kernelAl,
   Sha3X3.InPlaceAll.kernelAl, Sha3X3r.InPlaceAll.kernelAl, NeonX3.InPlaceAll.kernelAl,
   Sha3X3u.InPlaceAll.kernelAl, Sha3X3s.InPlaceAll.kernelAl]

theorem table_shape : table.shape = armShape2 := rfl

/-- **The in-place keccak320 AArch64 library theorem.** -/
theorem lib_inplace_arm_all : ∀ K ∈ table, ∀ (off count : Nat) (input : Int → BitVec 64) (S : State (BitVec 64)),
    K320.LibArmAl.EntryArmAl K.name off count input S → K320.Library.LibOk table K off count input S :=
  lib_of_shape table armShape2 table_shape armShape2_ok

end Keccaktree.Kernels.K320.ArmLibInPlace
