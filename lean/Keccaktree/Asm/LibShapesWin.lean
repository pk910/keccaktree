import Keccaktree.Asm.LibShapes3
import Keccaktree.Asm.LibWin64
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
/-!
# The Win64 x86-64 table (`lib/windows_amd64`)

The kernels of `lib/windows_amd64` have the tail-call graph of the `lib/linux_amd64` ones (`LibTable.x86Shape3`:
`x86_glue.py` checks each Windows program's `tailcall` / `jcct` targets against it; the hybrid stub's are in
`Kernels/Win/Avx2Hybrid/Lib.lean`).  The library theorem for a Win64 table is `LibTable.lib_of_shape` at the Win64
calling convention `LibWin64.EntryWin`; `LibWin64.Digest` is the digest predicate of `LibX86`, word for word.
New file: `LibShapes.lean` / `LibShapes3.lean` are untouched.
-/
namespace Keccaktree.Asm.LibTableWin
open Keccaktree.Asm Keccaktree.Asm.X86 Keccaktree.Asm.LibWin64 Library

/-- The two digest predicates are the same statement. -/
theorem digest_eq : LibWin64.Digest = LibX86.Digest := rfl

/-- **The library theorem for a Win64 table of a given shape.** -/
theorem lib_of_shape_win (T : Table X86.isa EntryWin Digest) (sh : List (String × Nat × List String))
    (hT : T.shape = sh) (hok : shapeOk sh = true) :
    ∀ K ∈ T, ∀ (off count : Nat) (input : Int → BitVec 64) (S : State (BitVec 64)),
      EntryWin K.name off count input S → LibOk T K off count input S :=
  LibTable.lib_of_shape T sh hT hok

/-- **The Win64 library, every shipped keccak256 kernel symbol** (the shape of the Linux library, hybrid dispatcher
included). -/
theorem lib_win_3 (T : Table X86.isa EntryWin Digest) (hT : T.shape = LibTable.x86Shape3) :
    ∀ K ∈ T, ∀ (off count : Nat) (input : Int → BitVec 64) (S : State (BitVec 64)),
      EntryWin K.name off count input S → LibOk T K off count input S :=
  lib_of_shape_win T LibTable.x86Shape3 hT LibTable.x86Shape3_ok

end Keccaktree.Asm.LibTableWin
