import Keccaktree.Kernels.K320.RvLibU
import Keccaktree.Kernels.K320.LibRvChB
import Keccaktree.Kernels.K320.RvvV8.AllUB
import Keccaktree.Kernels.K320.RvvZvkbV8.AllUB
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
/-!
# The keccak320 RISC-V library at any buffer alignment, all four kernels, VLEN = 512

The keccak320 analogue of `Kernels/RvLibUV8.lean`, stated over `Riscv.isaChB 8 ch ch8` for every legal e64
choice `ch` (`Riscv.LegalVl`) and every legal e8 choice `ch8` (`Riscv.LegalVl8`), not only the deterministic
`vl = min(avl, VLMAX)`: the scalar kernels (`AllU.kernelU_ch`, lifted by `LibRvChB.liftChB`: no e8 instruction)
and the RVV kernels (`AllUB.kernelUB`), in the order of `K320.LibTable.rvShape`.
-/
namespace Keccaktree.Kernels.K320.RvLibUV
open Keccaktree.Asm Keccaktree.Asm.X86 Keccaktree.Kernels.K320.RiscvBytes
open Keccaktree.Kernels.RiscvBytes hiding nodeWordsB DigestB nodeWordsB_zero digestB_zero

def table8U (ch : Nat → Nat) (ch8 : Nat → Nat → Nat) (hch : Riscv.LegalVl 8 ch) (hch8 : Riscv.LegalVl8 8 ch8)
    (mi mo : Nat) (hmi : mi < 8) (hmo : mo < 8) :
    K320.Library.Table (Riscv.isaChB 8 ch ch8) (K320.LibRvU.EntryRvU mi mo) (DigestB mi mo) :=
  [LibRvChB.liftChB ch8 (K320.Rv64X1.AllU.kernelU_ch 8 mi mo ch hmi hmo) LibRvChB.rv64_noE8,
    LibRvChB.liftChB ch8 (K320.ZbbX1.AllU.kernelU_ch 8 mi mo ch hmi hmo) LibRvChB.zbb_noE8,
    K320.RvvV8.AllUB.kernelUB ch ch8 hch hch8 mi mo hmi hmo, K320.RvvZvkbV8.AllUB.kernelUB ch ch8 hch hch8 mi mo hmi hmo]

theorem shape8U (ch : Nat → Nat) (ch8 : Nat → Nat → Nat) (hch : Riscv.LegalVl 8 ch) (hch8 : Riscv.LegalVl8 8 ch8)
    (mi mo : Nat) (hmi : mi < 8) (hmo : mo < 8) :
    (table8U ch ch8 hch hch8 mi mo hmi hmo).shape = K320.LibTable.rvShape := rfl

/-- **The keccak320 RISC-V library at VLEN = 512, any buffer alignment, any legal e64 and e8 `vl` choice.** -/
theorem lib8U (ch : Nat → Nat) (ch8 : Nat → Nat → Nat) (hch : Riscv.LegalVl 8 ch) (hch8 : Riscv.LegalVl8 8 ch8)
    (mi mo : Nat) (hmi : mi < 8) (hmo : mo < 8) :
    ∀ K ∈ table8U ch ch8 hch hch8 mi mo hmi hmo, ∀ (off count : Nat) (input : Int → BitVec 64) (S : State (BitVec 64)),
      K320.LibRvU.EntryRvU mi mo K.name off count input S →
      K320.Library.LibOk (table8U ch ch8 hch hch8 mi mo hmi hmo) K off count input S :=
  fun K hK off count input S hS => K320.LibRvU.libOk_of_stop _ K hK
    (K320.LibRvU.targets_nil _ (shape8U ch ch8 hch hch8 mi mo hmi hmo) K hK) off count input S hS

end Keccaktree.Kernels.K320.RvLibUV
