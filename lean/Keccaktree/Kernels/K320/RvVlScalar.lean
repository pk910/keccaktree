import Keccaktree.Asm.RiscvEntryCtl
import Keccaktree.Kernels.K320.Rv64X1.Program
import Keccaktree.Kernels.K320.ZbbX1.Program
/-!
# The scalar RISC-V keccak320 kernels never read the vector length they are entered with

As `Kernels/RvVl.lean`, for the keccak320 twins of rv64_x1 and zbb_x1 (written by lean/mk_k320_rv.py):
the index intervals where `vl` may still hold the caller's value are the whole program from the entry to the
`ret` (indices 1..5436 resp. 1..3504; the twins have no vector instruction and no `vsetvli`; the alignment
`nop` after the `ret` is not reachable).
-/
namespace Keccaktree.Kernels.K320.RvVlScalar
open Keccaktree.Asm Keccaktree.Asm.Riscv

def rv64_x1 : List (Nat × Nat) := [(1, 5437)]
def zbb_x1 : List (Nat × Nat) := [(1, 3505)]

set_option maxRecDepth 100000 in
theorem rv64_x1_ok : AnnOk K320.Rv64X1.prog (vlAnn rv64_x1) := vlAnnOk_sound _ _ (by decide +kernel)
set_option maxRecDepth 100000 in
theorem zbb_x1_ok : AnnOk K320.ZbbX1.prog (vlAnn zbb_x1) := vlAnnOk_sound _ _ (by decide +kernel)

theorem entries : vlAnn rv64_x1 1 = X86.Dom.all ∧ vlAnn zbb_x1 1 = X86.Dom.all := by decide

end Keccaktree.Kernels.K320.RvVlScalar
