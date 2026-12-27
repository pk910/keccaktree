import Keccaktree.Asm.LibShapes3
import Keccaktree.Kernels.X86Lib
import Keccaktree.Kernels.Avx2Hybrid.Lib
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
/-!
# The x86-64 library with `avx2_hybrid`: all fifteen keccak256 kernel symbols of `lib/linux_amd64`

`table3` = the fourteen kernels of `X86Lib.table` and the per-core dispatcher.  `lib_x86_all3`: from the
entry state of any of the fifteen symbols the library run halts without a model fault with every
node's digest in the output buffer; for `avx2_hybrid` for any table contents and `rdpid` / `cpuid` results.
-/
namespace Keccaktree.Kernels.X86Lib
open Keccaktree.Asm Keccaktree.Asm.X86 Keccaktree.Asm.LibX86 Keccaktree.Asm.LibTable

def table3 : Library.Table X86.isa EntryX86 Digest := table ++ [Avx2Hybrid.kernel]

theorem table3_shape : table3.shape = x86Shape3 := rfl

/-- **The x86-64 library theorem, hybrid dispatcher included.** -/
theorem lib_x86_all3 : ∀ K ∈ table3, ∀ (off count : Nat) (input : Int → BitVec 64)
    (S : State (BitVec 64)), EntryX86 K.name off count input S → Library.LibOk table3 K off count input S :=
  lib_x86_3 table3 table3_shape

end Keccaktree.Kernels.X86Lib
