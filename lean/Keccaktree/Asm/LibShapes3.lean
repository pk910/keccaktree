import Keccaktree.Asm.LibShapes
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
/-!
# The x86-64 table with the per-core dispatcher

`x86Shape3` = `x86Shape2` and `keccaktree_keccak256_avx2_hybrid`, which tail-calls avx2_x8 or avx2_x6
(`Kernels/Avx2Hybrid/Lib.lean`: proved for any table contents and any `rdpid` / `cpuid` results).
A separate file: `LibShapes.lean` is imported by the AArch64 tables too and stays as it is.
-/
namespace Keccaktree.Asm.LibTable
open Keccaktree.Asm Keccaktree.Asm.X86 Keccaktree.Asm.LibX86 Library

/-- The x86-64 kernels of main, with the hybrid dispatcher. -/
def x86Shape3 : List (String × Nat × List String) :=
  x86Shape2 ++ [(sym "avx2_hybrid", 5, [sym "avx2_x8", sym "avx2_x6"])]

theorem x86Shape3_ok : shapeOk x86Shape3 = true := by decide

/-- **The x86-64 library of main, every shipped keccak256 kernel symbol.** -/
theorem lib_x86_3 (T : Table X86.isa EntryX86 Digest) (hT : T.shape = x86Shape3) :
    ∀ K ∈ T, ∀ (off count : Nat) (input : Int → BitVec 64) (S : State (BitVec 64)),
      EntryX86 K.name off count input S → LibOk T K off count input S :=
  lib_of_shape T x86Shape3 hT x86Shape3_ok

end Keccaktree.Asm.LibTable
