import Keccaktree.Asm.ArmEntryCtl
import Keccaktree.Kernels.K320.ScalarX1.Program
/-!
# The AArch64 keccak320 kernels never read the flags they are entered with

As `Kernels/ArmFlags.lean`, for the keccak320 twins (written by lean/mk_k320_scalar_x1.py).
-/
namespace Keccaktree.Kernels.K320.ArmFlags
open Keccaktree.Asm Keccaktree.Asm.Arm

def scalar_x1 : List (Nat × Nat) := [(0, 2477), (2478, 2485)]

set_option maxRecDepth 100000 in
theorem scalar_x1_ok : AnnOk K320.ScalarX1.prog (flagAnn scalar_x1) := flagAnnOk_sound _ _ (by decide +kernel)

/-- The entry (index 0) is in the dirty set of the annotation. -/
theorem entries : flagAnn scalar_x1 0 = X86.Dom.all := by decide

end Keccaktree.Kernels.K320.ArmFlags
