import Keccaktree.Asm.RiscvEntryCtl
import Keccaktree.Kernels.K320.Rvv.Program
import Keccaktree.Kernels.K320.RvvZvkb.Program
/-!
# The keccak320 RVV kernels never read the vector length they are entered with

As `Kernels/RvVl.lean` (`rvv`, `rvv_zvkb`, `rvv_ok`, `rvv_zvkb_ok`, `entries`), for the keccak320 RVV twins:
the index intervals where `vl` may still hold the caller's value (`Riscv.annotate` from the entry, index 1)
form a consistent annotation, checked by the kernel: no vector instruction runs there; `vl` becomes
defined only through `vsetvli`.  So the theorems hold for any `vl`/`vtype` at the call.
-/
namespace Keccaktree.Kernels.K320.RvVlV
open Keccaktree.Asm Keccaktree.Asm.Riscv

def rvv : List (Nat × Nat) := [(1, 13), (399, 400)]
def rvv_zvkb : List (Nat × Nat) := [(1, 13), (255, 256)]

set_option maxRecDepth 100000 in
theorem rvv_ok : AnnOk K320.Rvv.prog (vlAnn rvv) := vlAnnOk_sound _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
theorem rvv_zvkb_ok : AnnOk K320.RvvZvkb.prog (vlAnn rvv_zvkb) := vlAnnOk_sound _ _ (by decide +kernel)

theorem entries : vlAnn rvv 1 = X86.Dom.all ∧ vlAnn rvv_zvkb 1 = X86.Dom.all := by decide

end Keccaktree.Kernels.K320.RvVlV
