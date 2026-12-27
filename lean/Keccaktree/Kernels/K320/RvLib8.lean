import Keccaktree.Kernels.K320.Rv64X1.All
import Keccaktree.Kernels.K320.ZbbX1.All
import Keccaktree.Kernels.K320.RvvV8.All
import Keccaktree.Kernels.K320.RvvZvkbV8.All
/-! # The keccak320 RISC-V library at VLEN = 512 (aligned buffers)

The keccak320 analogue of `Kernels/RvLib8.lean` (`table8`, `shape8`, `lib8`, `table8ch`, `shape8ch`,
`lib8ch`): the four RISC-V kernels in the order of `K320.LibTable.rvShape`. -/
namespace Keccaktree.Kernels.K320.RvLib
open Keccaktree.Asm Keccaktree.Asm.X86 Keccaktree.Kernels.K320.RvvBase

/-- The keccak320 RISC-V library at VLEN = 512 (`vlmax = 8`): the four kernels in the order of `rvShape`. -/
def table8 : K320.Library.Table (Riscv.isa 8) K320.LibTable.EntryRv Digest :=
  [Rv64X1.All.kernel 8, ZbbX1.All.kernel 8, RvvV8.All.kernel, RvvZvkbV8.All.kernel]

theorem shape8 : (table8).shape = K320.LibTable.rvShape := rfl

/-- **The keccak320 RISC-V library at VLEN = 512**: from the entry state of any of its kernels (any `vl` at the
call), on any number of nodes, the library run halts without a model fault with every node's digest in place. -/
theorem lib8 : ∀ K ∈ table8, ∀ (off count : Nat) (input : Int → BitVec 64) (S : State (BitVec 64)),
    K320.LibTable.EntryRv K.name off count input S → K320.Library.LibOk (table8) K off count input S :=
  K320.LibTable.lib_rv 8 (table8) shape8

/-- The library at VLEN = 512 under any legal vector-length choice `ch` (RVV 1.0 §6.3). -/
def table8ch (ch : Nat → Nat) (hch : Riscv.LegalVl 8 ch) :
    K320.Library.Table (Riscv.isaCh 8 ch) K320.LibTable.EntryRv Digest :=
  [Rv64X1.All.kernel_ch 8 ch, ZbbX1.All.kernel_ch 8 ch, RvvV8.All.kernel_ch ch hch, RvvZvkbV8.All.kernel_ch ch hch]

theorem shape8ch (ch : Nat → Nat) (hch : Riscv.LegalVl 8 ch) : (table8ch ch hch).shape = K320.LibTable.rvShape := rfl

/-- **The keccak320 RISC-V library at VLEN = 512, any legal `vl` choice.** -/
theorem lib8ch (ch : Nat → Nat) (hch : Riscv.LegalVl 8 ch) : ∀ K ∈ table8ch ch hch,
    ∀ (off count : Nat) (input : Int → BitVec 64) (S : State (BitVec 64)),
    K320.LibTable.EntryRv K.name off count input S → K320.Library.LibOk (table8ch ch hch) K off count input S :=
  RvvBase.lib_rv_ch 8 ch (table8ch ch hch) (shape8ch ch hch)

end Keccaktree.Kernels.K320.RvLib
