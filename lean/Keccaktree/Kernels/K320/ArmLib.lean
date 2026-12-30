import Keccaktree.Asm.K320.LibShapes
import Keccaktree.Kernels.K320.ScalarX1.All
import Keccaktree.Kernels.K320.Sha3X2.All
import Keccaktree.Kernels.K320.NeonX2.All
import Keccaktree.Kernels.K320.Sha3X3.All
import Keccaktree.Kernels.K320.Sha3X3r.All
import Keccaktree.Kernels.K320.NeonX3.All
import Keccaktree.Kernels.K320.Sha3X3u.All
import Keccaktree.Kernels.K320.Sha3X3s.All
set_option linter.unusedVariables false
/-!
# The keccak320 AArch64 library: all eight kernels, every count, every node

As `Kernels/ArmLib.lean` for the keccak320 twins (80-byte nodes, 40-byte digests), in the order of
`K320.LibTable.armShape2`.  `lib_arm_all`: from the library's AArch64 entry state of any kernel (any
flags) on any number of nodes, the run — the kernel and the kernel it hands the remaining nodes over
to — halts without a model fault with every node's keccak320 digest in place.
-/
namespace Keccaktree.Kernels.K320.ArmLib
open Keccaktree.Asm Keccaktree.Asm.X86 Keccaktree.Asm.K320.LibTable

def table : K320.Library.Table Arm.isa EntryArm K320.LibX86.Digest :=
  [ScalarX1.All.kernel, Sha3X2.All.kernel, NeonX2.All.kernel, Sha3X3.All.kernel, Sha3X3r.All.kernel, NeonX3.All.kernel,
   Sha3X3u.All.kernel, Sha3X3s.All.kernel]

theorem table_shape : table.shape = armShape2 := rfl

/-- **The keccak320 AArch64 library theorem.** -/
theorem lib_arm_all : ∀ K ∈ table, ∀ (off count : Nat) (input : Int → BitVec 64) (S : State (BitVec 64)),
    EntryArm K.name off count input S → K320.Library.LibOk table K off count input S :=
  lib_arm_2 table table_shape

end Keccaktree.Kernels.K320.ArmLib
