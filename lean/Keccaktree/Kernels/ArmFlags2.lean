import Keccaktree.Asm.ArmEntryCtl
import Keccaktree.Kernels.Sha3X3u.Program
import Keccaktree.Kernels.Sha3X3s.Program
/-!
# sha3_x3u and sha3_x3s never read the flags they are entered with

The flag annotations of the two AArch64 kernels added after `Kernels/ArmFlags.lean` was written
(same statement, same check; a separate file so that the proofs of the first six kernels are
not rebuilt).
-/
namespace Keccaktree.Kernels.ArmFlags
open Keccaktree.Asm Keccaktree.Asm.Arm

def sha3_x3u : List (Nat × Nat) := [(0, 1)]
def sha3_x3s : List (Nat × Nat) := [(0, 1)]

set_option maxRecDepth 100000 in
theorem sha3_x3u_ok : AnnOk Sha3X3u.prog (flagAnn sha3_x3u) := flagAnnOk_sound _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
theorem sha3_x3s_ok : AnnOk Sha3X3s.prog (flagAnn sha3_x3s) := flagAnnOk_sound _ _ (by decide +kernel)

/-- The entry (index 0) is in the dirty set of both annotations. -/
theorem entries2 : flagAnn sha3_x3u 0 = X86.Dom.all ∧ flagAnn sha3_x3s 0 = X86.Dom.all := by decide

end Keccaktree.Kernels.ArmFlags
