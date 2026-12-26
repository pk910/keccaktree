import Keccaktree.Asm.LibShapes
import Keccaktree.Kernels.X86X1.Lib
import Keccaktree.Kernels.Avx2X2.Lib
import Keccaktree.Kernels.Avx2X4.Lib
import Keccaktree.Kernels.Avx2X5.Lib
import Keccaktree.Kernels.Avx2X6.Lib
import Keccaktree.Kernels.Avx2X8.Lib
import Keccaktree.Kernels.Avx2X9.Lib
import Keccaktree.Kernels.Avx2X10.Lib
import Keccaktree.Kernels.Avx512vlX4.Lib
import Keccaktree.Kernels.Avx512vlX4d.Lib
import Keccaktree.Kernels.Avx512X8.Lib
import Keccaktree.Kernels.Avx512X8d.Lib
import Keccaktree.Kernels.Avx512X9.Lib
import Keccaktree.Kernels.Avx512X9d.Lib
set_option linter.unusedVariables false
/-!
# The x86-64 library: all fourteen proved kernels, every count, every node

The table of the x86-64 kernels' library theorems (`kernel` of each `Lib`, in the order of
`LibTable.x86Shape2`, the tail-call graph of the shipped library).  The runtime thresholds of
avx2_x4 and avx2_x10 are gone from the library, so the table no longer depends on a configuration.
`lib_x86_all`: from the x86-64 entry state of any kernel (`EntryX86`: any flags, masks and vector
length at a call or tail call), the library run halts without a model fault with every node's
digest in the output buffer.  `avx2_hybrid` is not in the table (`LibShapes.lean`).
-/
namespace Keccaktree.Kernels.X86Lib
open Keccaktree.Asm Keccaktree.Asm.X86 Keccaktree.Asm.LibX86 Keccaktree.Asm.LibTable

def table : Library.Table X86.isa EntryX86 Digest :=
  [X86X1.Lib.kernel, Avx2X2.Lib.kernel, Avx2X4.Lib.kernel, Avx2X5.Lib.kernel, Avx2X6.Lib.kernel, Avx2X8.Lib.kernel,
   Avx2X9.Lib.kernel, Avx2X10.Lib.kernel, Avx512vlX4.Lib.kernel, Avx512vlX4d.Lib.kernel, Avx512X8.Lib.kernel,
   Avx512X8d.Lib.kernel, Avx512X9.Lib.kernel, Avx512X9d.Lib.kernel]

theorem table_shape : table.shape = x86Shape2 := rfl

/-- **The x86-64 library theorem.** -/
theorem lib_x86_all : ∀ K ∈ table, ∀ (off count : Nat) (input : Int → BitVec 64)
    (S : State (BitVec 64)), EntryX86 K.name off count input S → Library.LibOk table K off count input S :=
  lib_x86_2 table table_shape

end Keccaktree.Kernels.X86Lib
