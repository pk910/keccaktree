import Keccaktree.Kernels.K320.Rv64X1.All
import Keccaktree.Kernels.K320.ZbbX1.All
import Keccaktree.Kernels.K320.RvvV4.All
import Keccaktree.Kernels.K320.RvvZvkbV4.All
/-! # The keccak320 RISC-V library at VLEN = 256 (aligned buffers)

The keccak320 analogue of `Kernels/RvLib4.lean` (`table4`, `shape4`, `lib4`, `table4ch`, `shape4ch`,
`lib4ch`): the four RISC-V kernels in the order of `K320.LibTable.rvShape`. -/
namespace Keccaktree.Kernels.K320.RvLib
open Keccaktree.Asm Keccaktree.Asm.X86 Keccaktree.Kernels.K320.RvvBase

/-- The keccak320 RISC-V library at VLEN = 256 (`vlmax = 4`): the four kernels in the order of `rvShape`. -/
def table4 : K320.Library.Table (Riscv.isa 4) K320.LibTable.EntryRv Digest :=
  [Rv64X1.All.kernel 4, ZbbX1.All.kernel 4, RvvV4.All.kernel, RvvZvkbV4.All.kernel]

theorem shape4 : (table4).shape = K320.LibTable.rvShape := rfl

/-- **The keccak320 RISC-V library at VLEN = 256**: from the entry state of any of its kernels (any `vl` at the
call), on any number of nodes, the library run halts without a model fault with every node's digest in place. -/
theorem lib4 : ∀ K ∈ table4, ∀ (off count : Nat) (input : Int → BitVec 64) (S : State (BitVec 64)),
    K320.LibTable.EntryRv K.name off count input S → K320.Library.LibOk (table4) K off count input S :=
  K320.LibTable.lib_rv 4 (table4) shape4

/-- The library at VLEN = 256 under any legal vector-length choice `ch` (RVV 1.0 §6.3). -/
def table4ch (ch : Nat → Nat) (hch : Riscv.LegalVl 4 ch) :
    K320.Library.Table (Riscv.isaCh 4 ch) K320.LibTable.EntryRv Digest :=
  [Rv64X1.All.kernel_ch 4 ch, ZbbX1.All.kernel_ch 4 ch, RvvV4.All.kernel_ch ch hch, RvvZvkbV4.All.kernel_ch ch hch]

theorem shape4ch (ch : Nat → Nat) (hch : Riscv.LegalVl 4 ch) : (table4ch ch hch).shape = K320.LibTable.rvShape := rfl

/-- **The keccak320 RISC-V library at VLEN = 256, any legal `vl` choice.** -/
theorem lib4ch (ch : Nat → Nat) (hch : Riscv.LegalVl 4 ch) : ∀ K ∈ table4ch ch hch,
    ∀ (off count : Nat) (input : Int → BitVec 64) (S : State (BitVec 64)),
    K320.LibTable.EntryRv K.name off count input S → K320.Library.LibOk (table4ch ch hch) K off count input S :=
  RvvBase.lib_rv_ch 4 ch (table4ch ch hch) (shape4ch ch hch)

end Keccaktree.Kernels.K320.RvLib
