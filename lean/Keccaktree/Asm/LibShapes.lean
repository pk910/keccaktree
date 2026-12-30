import Keccaktree.Asm.LibTable
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
/-!
# The kernel tables of the library as shipped (main 4913aa0)

`LibTable.x86Shape` / `armShape` are the tail-call graphs of the library the first proofs were
built on (src/ at 2ecd734).  Since then the AVX2 runtime thresholds were removed (avx2_x4 no
longer hands its tail to avx2_x2; avx2_x9 and avx2_x10 may also tail-call avx2_x2) and
sha3_x3u / sha3_x3s were added.  The shapes below are read off the `tailcall` / `jcct`
instructions of the programs imported from `lib/` (`lean/import_lib.py`).  `LibTable.lean` itself
is unchanged (every RISC-V and AArch64 kernel module imports it); the RISC-V shape is unchanged.

`avx2_hybrid` (a per-call dispatcher that tail-calls avx2_x8 or avx2_x6) is **not** in the x86
table: it executes `rdpid`, `cpuid` and byte accesses to a writable table, which the x86 model
does not have.  `Dispatch.lean` treats it as a call of one of its two targets.
-/
namespace Keccaktree.Asm.LibTable
open Keccaktree.Asm Keccaktree.Asm.X86 Keccaktree.Asm.LibX86 Library

/-- The x86-64 kernels of main: symbol, rank, tail-call targets. -/
def x86Shape2 : List (String × Nat × List String) := [
  (sym "x86_x1", 0, []),
  (sym "avx2_x2", 1, [sym "x86_x1"]),
  (sym "avx2_x4", 2, [sym "x86_x1"]),
  (sym "avx2_x5", 3, [sym "avx2_x4", sym "x86_x1"]),
  (sym "avx2_x6", 4, [sym "avx2_x4", sym "avx2_x5", sym "x86_x1"]),
  (sym "avx2_x8", 4, [sym "avx2_x4", sym "avx2_x5", sym "x86_x1"]),
  (sym "avx2_x9", 5, [sym "avx2_x2", sym "avx2_x4", sym "avx2_x5", sym "avx2_x8", sym "x86_x1"]),
  (sym "avx2_x10", 5, [sym "avx2_x2", sym "avx2_x4", sym "avx2_x5", sym "avx2_x8", sym "x86_x1"]),
  (sym "avx512vl_x4", 1, [sym "x86_x1"]),
  (sym "avx512vl_x4d", 1, [sym "x86_x1"]),
  (sym "avx512_x8", 2, [sym "avx512vl_x4", sym "x86_x1"]),
  (sym "avx512_x8d", 2, [sym "avx512vl_x4d", sym "x86_x1"]),
  (sym "avx512_x9", 3, [sym "avx512_x8", sym "avx512vl_x4", sym "x86_x1"]),
  (sym "avx512_x9d", 3, [sym "avx512_x8d", sym "avx512vl_x4d", sym "x86_x1"])]

/-- The AArch64 kernels of main. -/
def armShape2 : List (String × Nat × List String) := [
  (sym "scalar_x1", 0, []),
  (sym "sha3_x2", 0, []),
  (sym "neon_x2", 0, []),
  (sym "sha3_x3", 1, [sym "scalar_x1"]),
  (sym "sha3_x3r", 1, [sym "sha3_x2"]),
  (sym "neon_x3", 1, [sym "scalar_x1"]),
  (sym "sha3_x3u", 1, [sym "sha3_x2", sym "scalar_x1"]),
  (sym "sha3_x3s", 1, [sym "scalar_x1"])]

theorem x86Shape2_ok : shapeOk x86Shape2 = true := by decide
theorem armShape2_ok : shapeOk armShape2 = true := by decide

/-- **The x86-64 library of main** (no runtime configuration any more). -/
theorem lib_x86_2 (T : Table X86.isa EntryX86 Digest) (hT : T.shape = x86Shape2) :
    ∀ K ∈ T, ∀ (off count : Nat) (input : Int → BitVec 64) (S : State (BitVec 64)),
      EntryX86 K.name off count input S → LibOk T K off count input S :=
  lib_of_shape T x86Shape2 hT x86Shape2_ok

/-- **The AArch64 library of main.** -/
theorem lib_arm_2 (T : Table Arm.isa EntryArm Digest) (hT : T.shape = armShape2) :
    ∀ K ∈ T, ∀ (off count : Nat) (input : Int → BitVec 64) (S : State (BitVec 64)),
      EntryArm K.name off count input S → LibOk T K off count input S :=
  lib_of_shape T armShape2 hT armShape2_ok

end Keccaktree.Asm.LibTable
