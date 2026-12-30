import Keccaktree.Asm.ArmEntryCtl
import Keccaktree.Kernels.K320.Sha3X2.Program
import Keccaktree.Kernels.K320.NeonX2.Program
/-!
# The AArch64 keccak320 two-node kernels never read the flags they are entered with

As `Kernels/ArmFlags.lean`, for the keccak320 twins of sha3_x2 / neon_x2 (written by
`lean/gen_all_arm.py --k320-flags`; the scalar_x1 twin is in `Kernels/K320/ArmFlags.lean`).
-/
namespace Keccaktree.Kernels.K320.ArmFlags2
open Keccaktree.Asm Keccaktree.Asm.Arm

def sha3_x2 : List (Nat × Nat) := [(0, 9), (1625, 1630)]
def neon_x2 : List (Nat × Nat) := [(0, 9), (3842, 3847)]

set_option maxRecDepth 100000 in
theorem sha3_x2_ok : AnnOk K320.Sha3X2.prog (flagAnn sha3_x2) := flagAnnOk_sound _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
theorem neon_x2_ok : AnnOk K320.NeonX2.prog (flagAnn neon_x2) := flagAnnOk_sound _ _ (by decide +kernel)

/-- The entry (index 0) is in the dirty set of every annotation. -/
theorem entries : flagAnn sha3_x2 0 = X86.Dom.all ∧ flagAnn neon_x2 0 = X86.Dom.all := by decide

end Keccaktree.Kernels.K320.ArmFlags2
