import Keccaktree.Asm.ArmEntryCtl
import Keccaktree.Kernels.K320.Sha3X3.Program
import Keccaktree.Kernels.K320.Sha3X3r.Program
import Keccaktree.Kernels.K320.NeonX3.Program
import Keccaktree.Kernels.K320.Sha3X3u.Program
import Keccaktree.Kernels.K320.Sha3X3s.Program
/-!
# The AArch64 keccak320 three-node kernels never read the flags they are entered with

As `Kernels/ArmFlags.lean`, for the keccak320 twins of sha3_x3 / sha3_x3r / neon_x3 / sha3_x3u / sha3_x3s
(written by `lean/gen_all_arm.py --k320-flags3`).
-/
namespace Keccaktree.Kernels.K320.ArmFlags3
open Keccaktree.Asm Keccaktree.Asm.Arm

def sha3_x3 : List (Nat × Nat) := [(0, 1)]
def sha3_x3r : List (Nat × Nat) := [(0, 1)]
def neon_x3 : List (Nat × Nat) := [(0, 1)]
def sha3_x3u : List (Nat × Nat) := [(0, 1)]
def sha3_x3s : List (Nat × Nat) := [(0, 1)]

set_option maxRecDepth 100000 in
theorem sha3_x3_ok : AnnOk K320.Sha3X3.prog (flagAnn sha3_x3) := flagAnnOk_sound _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
theorem sha3_x3r_ok : AnnOk K320.Sha3X3r.prog (flagAnn sha3_x3r) := flagAnnOk_sound _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
theorem neon_x3_ok : AnnOk K320.NeonX3.prog (flagAnn neon_x3) := flagAnnOk_sound _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
theorem sha3_x3u_ok : AnnOk K320.Sha3X3u.prog (flagAnn sha3_x3u) := flagAnnOk_sound _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
theorem sha3_x3s_ok : AnnOk K320.Sha3X3s.prog (flagAnn sha3_x3s) := flagAnnOk_sound _ _ (by decide +kernel)

/-- The entry (index 0) is in the dirty set of every annotation. -/
theorem entries : flagAnn sha3_x3 0 = X86.Dom.all ∧ flagAnn sha3_x3r 0 = X86.Dom.all ∧ flagAnn neon_x3 0 = X86.Dom.all ∧ flagAnn sha3_x3u 0 = X86.Dom.all ∧ flagAnn sha3_x3s 0 = X86.Dom.all := by decide

end Keccaktree.Kernels.K320.ArmFlags3
