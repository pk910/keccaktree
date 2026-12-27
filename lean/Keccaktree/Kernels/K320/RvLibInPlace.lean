import Keccaktree.Kernels.K320.Rv64X1.InPlaceAll
import Keccaktree.Kernels.K320.ZbbX1.InPlaceAll
import Keccaktree.Kernels.K320.RvvV2.InPlaceAll
import Keccaktree.Kernels.K320.RvvZvkbV2.InPlaceAll
import Keccaktree.Kernels.K320.RvvV4.InPlaceAll
import Keccaktree.Kernels.K320.RvvZvkbV4.InPlaceAll
import Keccaktree.Kernels.K320.RvvV8.InPlaceAll
import Keccaktree.Kernels.K320.RvvZvkbV8.InPlaceAll
/-! The keccak320 copy of Kernels/RvLibInPlace.lean (counted substitutions: K320 kernels and statement layer). -/
set_option linter.unusedVariables false
/-!
# The keccak320 in-place RISC-V library at VLEN 128, 256, 512 (`vlmax` = 2, 4, 8)

One table per vector length, the four kernels' in-place theorems (`kernelAl`) in the order of
`K320.LibTable.rvShape`.  `lib_inplace<V>`: from the in-place RISC-V entry state of any kernel (`EntryRvAl`:
output = input buffer, any `vl` at the call), the library run halts without a model fault with every
node's digest in the buffer.
-/
namespace Keccaktree.Kernels.K320.RvLibInPlace
open Keccaktree.Asm Keccaktree.Asm.X86 Keccaktree.Asm.K320.LibRvAl Keccaktree.Asm.K320.LibTable

def table2 : K320.Library.Table (Riscv.alIsa 2).isaAl EntryRvAl K320.LibX86.Digest :=
  [K320.Rv64X1.InPlaceAll.kernelAl 2, K320.ZbbX1.InPlaceAll.kernelAl 2, K320.RvvV2.InPlaceAll.kernelAl, K320.RvvZvkbV2.InPlaceAll.kernelAl]
def table4 : K320.Library.Table (Riscv.alIsa 4).isaAl EntryRvAl K320.LibX86.Digest :=
  [K320.Rv64X1.InPlaceAll.kernelAl 4, K320.ZbbX1.InPlaceAll.kernelAl 4, K320.RvvV4.InPlaceAll.kernelAl, K320.RvvZvkbV4.InPlaceAll.kernelAl]
def table8 : K320.Library.Table (Riscv.alIsa 8).isaAl EntryRvAl K320.LibX86.Digest :=
  [K320.Rv64X1.InPlaceAll.kernelAl 8, K320.ZbbX1.InPlaceAll.kernelAl 8, K320.RvvV8.InPlaceAll.kernelAl, K320.RvvZvkbV8.InPlaceAll.kernelAl]

theorem shape2 : table2.shape = rvShape := rfl
theorem shape4 : table4.shape = rvShape := rfl
theorem shape8 : table8.shape = rvShape := rfl

/-- **The in-place RISC-V library at VLEN = 128.** -/
theorem lib_inplace2 : ∀ K ∈ table2, ∀ (off count : Nat) (input : Int → BitVec 64) (S : State (BitVec 64)),
    EntryRvAl K.name off count input S → K320.Library.LibOk table2 K off count input S :=
  lib_inplace_rv 2 table2 shape2

/-- **The in-place RISC-V library at VLEN = 256.** -/
theorem lib_inplace4 : ∀ K ∈ table4, ∀ (off count : Nat) (input : Int → BitVec 64) (S : State (BitVec 64)),
    EntryRvAl K.name off count input S → K320.Library.LibOk table4 K off count input S :=
  lib_inplace_rv 4 table4 shape4

/-- **The in-place RISC-V library at VLEN = 512.** -/
theorem lib_inplace8 : ∀ K ∈ table8, ∀ (off count : Nat) (input : Int → BitVec 64) (S : State (BitVec 64)),
    EntryRvAl K.name off count input S → K320.Library.LibOk table8 K off count input S :=
  lib_inplace_rv 8 table8 shape8

end Keccaktree.Kernels.K320.RvLibInPlace
