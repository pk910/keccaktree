import Keccaktree.Asm.Tools
import Keccaktree.Kernels.Avx2X4.Program
import Keccaktree.Kernels.NeonX3.Program
import Keccaktree.Kernels.X86X1.Program
import Keccaktree.Kernels.Avx512X9.Program
import Keccaktree.Kernels.Avx2X10.Program
import Keccaktree.Kernels.Avx2X9.Program
import Keccaktree.Kernels.Avx2X6.Program
import Keccaktree.Kernels.Avx2X5.Program
import Keccaktree.Kernels.Avx2X2.Program
import Keccaktree.Kernels.Avx2X8.Program
import Keccaktree.Kernels.Avx512vlX4.Program
import Keccaktree.Kernels.Avx512X8.Program
import Keccaktree.Kernels.Avx512vlX4d.Program
import Keccaktree.Kernels.Avx512X9d.Program
import Keccaktree.Kernels.Avx512X8d.Program
import Keccaktree.Kernels.NeonX2.Program
import Keccaktree.Kernels.Sha3X2.Program
import Keccaktree.Kernels.Sha3X3.Program
import Keccaktree.Kernels.Sha3X3r.Program
import Keccaktree.Kernels.Sha3X3u.Program
import Keccaktree.Kernels.Sha3X3s.Program
import Keccaktree.Kernels.ScalarX1.Program
import Keccaktree.Kernels.Rv64X1.Program
import Keccaktree.Kernels.ZbbX1.Program
import Keccaktree.Kernels.K320.X86X1.Program
import Keccaktree.Kernels.K320.ScalarX1.Program
import Keccaktree.Kernels.K320.Sha3X2.Program
import Keccaktree.Kernels.K320.NeonX2.Program
import Keccaktree.Kernels.K320.Sha3X3.Program
import Keccaktree.Kernels.K320.Sha3X3r.Program
import Keccaktree.Kernels.K320.Sha3X3u.Program
import Keccaktree.Kernels.K320.Sha3X3s.Program
import Keccaktree.Kernels.K320.NeonX3.Program
import Keccaktree.Kernels.K320.Rv64X1.Program
import Keccaktree.Kernels.K320.ZbbX1.Program
import Keccaktree.Kernels.K320.Rvv.Program
import Keccaktree.Kernels.K320.RvvZvkb.Program
import Keccaktree.Kernels.Rvv.Program
import Keccaktree.Kernels.RvvZvkb.Program
import Keccaktree.Kernels.Win.X86X1.Program
import Keccaktree.Kernels.Win.K320.X86X1.Program
import Keccaktree.Kernels.K320.Avx2X2.Program
import Keccaktree.Kernels.Win.Avx2X2.Program
import Keccaktree.Kernels.Win.K320.Avx2X2.Program
import Keccaktree.Kernels.K320.Avx2X4.Program
import Keccaktree.Kernels.Win.Avx2X4.Program
import Keccaktree.Kernels.Win.K320.Avx2X4.Program
import Keccaktree.Kernels.K320.Avx2X5.Program
import Keccaktree.Kernels.Win.Avx2X5.Program
import Keccaktree.Kernels.Win.K320.Avx2X5.Program
import Keccaktree.Kernels.K320.Avx2X6.Program
import Keccaktree.Kernels.Win.Avx2X6.Program
import Keccaktree.Kernels.Win.K320.Avx2X6.Program
import Keccaktree.Kernels.K320.Avx2X8.Program
import Keccaktree.Kernels.Win.Avx2X8.Program
import Keccaktree.Kernels.Win.K320.Avx2X8.Program
import Keccaktree.Kernels.K320.Avx2X9.Program
import Keccaktree.Kernels.Win.Avx2X9.Program
import Keccaktree.Kernels.Win.K320.Avx2X9.Program
import Keccaktree.Kernels.K320.Avx2X10.Program
import Keccaktree.Kernels.Win.Avx2X10.Program
import Keccaktree.Kernels.Win.K320.Avx2X10.Program
import Keccaktree.Kernels.K320.Avx2Hybrid.Program
import Keccaktree.Kernels.Win.Avx2Hybrid.Program
import Keccaktree.Kernels.Win.K320.Avx2Hybrid.Program
import Keccaktree.Kernels.K320.Avx512vlX4.Program
import Keccaktree.Kernels.Win.Avx512vlX4.Program
import Keccaktree.Kernels.Win.K320.Avx512vlX4.Program
import Keccaktree.Kernels.K320.Avx512vlX4d.Program
import Keccaktree.Kernels.Win.Avx512vlX4d.Program
import Keccaktree.Kernels.Win.K320.Avx512vlX4d.Program
import Keccaktree.Kernels.K320.Avx512X8.Program
import Keccaktree.Kernels.Win.Avx512X8.Program
import Keccaktree.Kernels.Win.K320.Avx512X8.Program
import Keccaktree.Kernels.K320.Avx512X8d.Program
import Keccaktree.Kernels.Win.Avx512X8d.Program
import Keccaktree.Kernels.Win.K320.Avx512X8d.Program
import Keccaktree.Kernels.K320.Avx512X9.Program
import Keccaktree.Kernels.Win.Avx512X9.Program
import Keccaktree.Kernels.Win.K320.Avx512X9.Program
import Keccaktree.Kernels.K320.Avx512X9d.Program
import Keccaktree.Kernels.Win.Avx512X9d.Program
import Keccaktree.Kernels.Win.K320.Avx512X9d.Program
import Keccaktree.Kernels.Avx2Hybrid.Program
/-! `kttool`: the proof-generation tools as a native executable.

    kttool scan    <kernel> <count> <fuel> <lanes>
    kttool matches <kernel> <count> <steps> <lanes>
-/
open Keccaktree.Asm.X86 Keccaktree.Asm.X86.Tools

/-- A kernel: its ISA tool, program, constants, entry. -/
structure Kernel where
  T : IsaTool
  prog : Array T.Instr
  rodata : Array (BitVec 64)
  entry : Nat

/-- The Win64 entry state of `name(output, input, count)`: `rcx`, `rdx`, `r8` (lib/windows_amd64). -/
def winInitState {α : Type} [Keccaktree.Asm.LaneOps α] (input : Int → α) (zero : α) (count entry : Nat) : State α :=
  { initState input zero count entry with
    gd := Vector.ofFn fun n : Fin 32 => Keccaktree.Asm.LaneOps.ptr
      (((((Vector.replicate 32 (⟨0, 0⟩ : Keccaktree.Asm.Addr)).set 1 ⟨rOutput, 0⟩).set 2 ⟨rInput, 0⟩).set 8 ⟨0, count⟩).set 4
        ⟨rStack, 1 <<< 20⟩)[n] }

/-- The x86 tool with the Win64 calling convention (count in `r8`). -/
def winTool : IsaTool :=
  { x86Tool with initState := fun input zero count entry => winInitState input zero count entry,
                 countOf := fun s => ((gx s 8).getD ⟨0, 0⟩).off.toNat }

def kernels : List (String × Kernel) :=
  [("win_x86_x1", ⟨winTool, Keccaktree.Kernels.Win.X86X1.prog, Keccaktree.Kernels.Win.X86X1.rodata, Keccaktree.Kernels.Win.X86X1.entry⟩),
   ("win_k320_x86_x1", ⟨{ winTool with k320 := true }, Keccaktree.Kernels.Win.K320.X86X1.prog, Keccaktree.Kernels.Win.K320.X86X1.rodata, Keccaktree.Kernels.Win.K320.X86X1.entry⟩),
   ("k320_avx2_x2", ⟨{ x86Tool with k320 := true }, Keccaktree.Kernels.K320.Avx2X2.prog, Keccaktree.Kernels.K320.Avx2X2.rodata, Keccaktree.Kernels.K320.Avx2X2.entry⟩),
   ("win_avx2_x2", ⟨winTool, Keccaktree.Kernels.Win.Avx2X2.prog, Keccaktree.Kernels.Win.Avx2X2.rodata, Keccaktree.Kernels.Win.Avx2X2.entry⟩),
   ("win_k320_avx2_x2", ⟨{ winTool with k320 := true }, Keccaktree.Kernels.Win.K320.Avx2X2.prog, Keccaktree.Kernels.Win.K320.Avx2X2.rodata, Keccaktree.Kernels.Win.K320.Avx2X2.entry⟩),
   ("k320_avx2_x4", ⟨{ x86Tool with k320 := true }, Keccaktree.Kernels.K320.Avx2X4.prog, Keccaktree.Kernels.K320.Avx2X4.rodata, Keccaktree.Kernels.K320.Avx2X4.entry⟩),
   ("win_avx2_x4", ⟨winTool, Keccaktree.Kernels.Win.Avx2X4.prog, Keccaktree.Kernels.Win.Avx2X4.rodata, Keccaktree.Kernels.Win.Avx2X4.entry⟩),
   ("win_k320_avx2_x4", ⟨{ winTool with k320 := true }, Keccaktree.Kernels.Win.K320.Avx2X4.prog, Keccaktree.Kernels.Win.K320.Avx2X4.rodata, Keccaktree.Kernels.Win.K320.Avx2X4.entry⟩),
   ("k320_avx2_x5", ⟨{ x86Tool with k320 := true }, Keccaktree.Kernels.K320.Avx2X5.prog, Keccaktree.Kernels.K320.Avx2X5.rodata, Keccaktree.Kernels.K320.Avx2X5.entry⟩),
   ("win_avx2_x5", ⟨winTool, Keccaktree.Kernels.Win.Avx2X5.prog, Keccaktree.Kernels.Win.Avx2X5.rodata, Keccaktree.Kernels.Win.Avx2X5.entry⟩),
   ("win_k320_avx2_x5", ⟨{ winTool with k320 := true }, Keccaktree.Kernels.Win.K320.Avx2X5.prog, Keccaktree.Kernels.Win.K320.Avx2X5.rodata, Keccaktree.Kernels.Win.K320.Avx2X5.entry⟩),
   ("k320_avx2_x6", ⟨{ x86Tool with k320 := true }, Keccaktree.Kernels.K320.Avx2X6.prog, Keccaktree.Kernels.K320.Avx2X6.rodata, Keccaktree.Kernels.K320.Avx2X6.entry⟩),
   ("win_avx2_x6", ⟨winTool, Keccaktree.Kernels.Win.Avx2X6.prog, Keccaktree.Kernels.Win.Avx2X6.rodata, Keccaktree.Kernels.Win.Avx2X6.entry⟩),
   ("win_k320_avx2_x6", ⟨{ winTool with k320 := true }, Keccaktree.Kernels.Win.K320.Avx2X6.prog, Keccaktree.Kernels.Win.K320.Avx2X6.rodata, Keccaktree.Kernels.Win.K320.Avx2X6.entry⟩),
   ("k320_avx2_x8", ⟨{ x86Tool with k320 := true }, Keccaktree.Kernels.K320.Avx2X8.prog, Keccaktree.Kernels.K320.Avx2X8.rodata, Keccaktree.Kernels.K320.Avx2X8.entry⟩),
   ("win_avx2_x8", ⟨winTool, Keccaktree.Kernels.Win.Avx2X8.prog, Keccaktree.Kernels.Win.Avx2X8.rodata, Keccaktree.Kernels.Win.Avx2X8.entry⟩),
   ("win_k320_avx2_x8", ⟨{ winTool with k320 := true }, Keccaktree.Kernels.Win.K320.Avx2X8.prog, Keccaktree.Kernels.Win.K320.Avx2X8.rodata, Keccaktree.Kernels.Win.K320.Avx2X8.entry⟩),
   ("k320_avx2_x9", ⟨{ x86Tool with k320 := true }, Keccaktree.Kernels.K320.Avx2X9.prog, Keccaktree.Kernels.K320.Avx2X9.rodata, Keccaktree.Kernels.K320.Avx2X9.entry⟩),
   ("win_avx2_x9", ⟨winTool, Keccaktree.Kernels.Win.Avx2X9.prog, Keccaktree.Kernels.Win.Avx2X9.rodata, Keccaktree.Kernels.Win.Avx2X9.entry⟩),
   ("win_k320_avx2_x9", ⟨{ winTool with k320 := true }, Keccaktree.Kernels.Win.K320.Avx2X9.prog, Keccaktree.Kernels.Win.K320.Avx2X9.rodata, Keccaktree.Kernels.Win.K320.Avx2X9.entry⟩),
   ("k320_avx2_x10", ⟨{ x86Tool with k320 := true }, Keccaktree.Kernels.K320.Avx2X10.prog, Keccaktree.Kernels.K320.Avx2X10.rodata, Keccaktree.Kernels.K320.Avx2X10.entry⟩),
   ("win_avx2_x10", ⟨winTool, Keccaktree.Kernels.Win.Avx2X10.prog, Keccaktree.Kernels.Win.Avx2X10.rodata, Keccaktree.Kernels.Win.Avx2X10.entry⟩),
   ("win_k320_avx2_x10", ⟨{ winTool with k320 := true }, Keccaktree.Kernels.Win.K320.Avx2X10.prog, Keccaktree.Kernels.Win.K320.Avx2X10.rodata, Keccaktree.Kernels.Win.K320.Avx2X10.entry⟩),
   ("k320_avx2_hybrid", ⟨{ x86Tool with k320 := true }, Keccaktree.Kernels.K320.Avx2Hybrid.prog, Keccaktree.Kernels.K320.Avx2Hybrid.rodata, Keccaktree.Kernels.K320.Avx2Hybrid.entry⟩),
   ("win_avx2_hybrid", ⟨winTool, Keccaktree.Kernels.Win.Avx2Hybrid.prog, Keccaktree.Kernels.Win.Avx2Hybrid.rodata, Keccaktree.Kernels.Win.Avx2Hybrid.entry⟩),
   ("win_k320_avx2_hybrid", ⟨{ winTool with k320 := true }, Keccaktree.Kernels.Win.K320.Avx2Hybrid.prog, Keccaktree.Kernels.Win.K320.Avx2Hybrid.rodata, Keccaktree.Kernels.Win.K320.Avx2Hybrid.entry⟩),
   ("k320_avx512vl_x4", ⟨{ x86Tool with k320 := true }, Keccaktree.Kernels.K320.Avx512vlX4.prog, Keccaktree.Kernels.K320.Avx512vlX4.rodata, Keccaktree.Kernels.K320.Avx512vlX4.entry⟩),
   ("win_avx512vl_x4", ⟨winTool, Keccaktree.Kernels.Win.Avx512vlX4.prog, Keccaktree.Kernels.Win.Avx512vlX4.rodata, Keccaktree.Kernels.Win.Avx512vlX4.entry⟩),
   ("win_k320_avx512vl_x4", ⟨{ winTool with k320 := true }, Keccaktree.Kernels.Win.K320.Avx512vlX4.prog, Keccaktree.Kernels.Win.K320.Avx512vlX4.rodata, Keccaktree.Kernels.Win.K320.Avx512vlX4.entry⟩),
   ("k320_avx512vl_x4d", ⟨{ x86Tool with k320 := true }, Keccaktree.Kernels.K320.Avx512vlX4d.prog, Keccaktree.Kernels.K320.Avx512vlX4d.rodata, Keccaktree.Kernels.K320.Avx512vlX4d.entry⟩),
   ("win_avx512vl_x4d", ⟨winTool, Keccaktree.Kernels.Win.Avx512vlX4d.prog, Keccaktree.Kernels.Win.Avx512vlX4d.rodata, Keccaktree.Kernels.Win.Avx512vlX4d.entry⟩),
   ("win_k320_avx512vl_x4d", ⟨{ winTool with k320 := true }, Keccaktree.Kernels.Win.K320.Avx512vlX4d.prog, Keccaktree.Kernels.Win.K320.Avx512vlX4d.rodata, Keccaktree.Kernels.Win.K320.Avx512vlX4d.entry⟩),
   ("k320_avx512_x8", ⟨{ x86Tool with k320 := true }, Keccaktree.Kernels.K320.Avx512X8.prog, Keccaktree.Kernels.K320.Avx512X8.rodata, Keccaktree.Kernels.K320.Avx512X8.entry⟩),
   ("win_avx512_x8", ⟨winTool, Keccaktree.Kernels.Win.Avx512X8.prog, Keccaktree.Kernels.Win.Avx512X8.rodata, Keccaktree.Kernels.Win.Avx512X8.entry⟩),
   ("win_k320_avx512_x8", ⟨{ winTool with k320 := true }, Keccaktree.Kernels.Win.K320.Avx512X8.prog, Keccaktree.Kernels.Win.K320.Avx512X8.rodata, Keccaktree.Kernels.Win.K320.Avx512X8.entry⟩),
   ("k320_avx512_x8d", ⟨{ x86Tool with k320 := true }, Keccaktree.Kernels.K320.Avx512X8d.prog, Keccaktree.Kernels.K320.Avx512X8d.rodata, Keccaktree.Kernels.K320.Avx512X8d.entry⟩),
   ("win_avx512_x8d", ⟨winTool, Keccaktree.Kernels.Win.Avx512X8d.prog, Keccaktree.Kernels.Win.Avx512X8d.rodata, Keccaktree.Kernels.Win.Avx512X8d.entry⟩),
   ("win_k320_avx512_x8d", ⟨{ winTool with k320 := true }, Keccaktree.Kernels.Win.K320.Avx512X8d.prog, Keccaktree.Kernels.Win.K320.Avx512X8d.rodata, Keccaktree.Kernels.Win.K320.Avx512X8d.entry⟩),
   ("k320_avx512_x9", ⟨{ x86Tool with k320 := true }, Keccaktree.Kernels.K320.Avx512X9.prog, Keccaktree.Kernels.K320.Avx512X9.rodata, Keccaktree.Kernels.K320.Avx512X9.entry⟩),
   ("win_avx512_x9", ⟨winTool, Keccaktree.Kernels.Win.Avx512X9.prog, Keccaktree.Kernels.Win.Avx512X9.rodata, Keccaktree.Kernels.Win.Avx512X9.entry⟩),
   ("win_k320_avx512_x9", ⟨{ winTool with k320 := true }, Keccaktree.Kernels.Win.K320.Avx512X9.prog, Keccaktree.Kernels.Win.K320.Avx512X9.rodata, Keccaktree.Kernels.Win.K320.Avx512X9.entry⟩),
   ("k320_avx512_x9d", ⟨{ x86Tool with k320 := true }, Keccaktree.Kernels.K320.Avx512X9d.prog, Keccaktree.Kernels.K320.Avx512X9d.rodata, Keccaktree.Kernels.K320.Avx512X9d.entry⟩),
   ("win_avx512_x9d", ⟨winTool, Keccaktree.Kernels.Win.Avx512X9d.prog, Keccaktree.Kernels.Win.Avx512X9d.rodata, Keccaktree.Kernels.Win.Avx512X9d.entry⟩),
   ("win_k320_avx512_x9d", ⟨{ winTool with k320 := true }, Keccaktree.Kernels.Win.K320.Avx512X9d.prog, Keccaktree.Kernels.Win.K320.Avx512X9d.rodata, Keccaktree.Kernels.Win.K320.Avx512X9d.entry⟩),
   ("avx2_hybrid", ⟨x86Tool, Keccaktree.Kernels.Avx2Hybrid.prog, Keccaktree.Kernels.Avx2Hybrid.rodata, Keccaktree.Kernels.Avx2Hybrid.entry⟩),
   ("avx2_x2", ⟨x86Tool, Keccaktree.Kernels.Avx2X2.prog, Keccaktree.Kernels.Avx2X2.rodata, Keccaktree.Kernels.Avx2X2.entry⟩),
   ("avx2_x5", ⟨x86Tool, Keccaktree.Kernels.Avx2X5.prog, Keccaktree.Kernels.Avx2X5.rodata, Keccaktree.Kernels.Avx2X5.entry⟩),
   ("avx2_x6", ⟨x86Tool, Keccaktree.Kernels.Avx2X6.prog, Keccaktree.Kernels.Avx2X6.rodata, Keccaktree.Kernels.Avx2X6.entry⟩),
   ("avx2_x9", ⟨x86Tool, Keccaktree.Kernels.Avx2X9.prog, Keccaktree.Kernels.Avx2X9.rodata, Keccaktree.Kernels.Avx2X9.entry⟩),
   ("avx2_x10", ⟨x86Tool, Keccaktree.Kernels.Avx2X10.prog, Keccaktree.Kernels.Avx2X10.rodata, Keccaktree.Kernels.Avx2X10.entry⟩),
   ("avx512_x9", ⟨x86Tool, Keccaktree.Kernels.Avx512X9.prog, Keccaktree.Kernels.Avx512X9.rodata, Keccaktree.Kernels.Avx512X9.entry⟩),
   ("x86_x1", ⟨x86Tool, Keccaktree.Kernels.X86X1.prog, Keccaktree.Kernels.X86X1.rodata, Keccaktree.Kernels.X86X1.entry⟩),
   ("neon_x3", ⟨armTool, Keccaktree.Kernels.NeonX3.prog, Keccaktree.Kernels.NeonX3.rodata, Keccaktree.Kernels.NeonX3.entry⟩),
   ("avx2_x4", ⟨x86Tool, Keccaktree.Kernels.Avx2X4.prog, Keccaktree.Kernels.Avx2X4.rodata, Keccaktree.Kernels.Avx2X4.entry⟩),
   ("avx2_x8", ⟨x86Tool, Keccaktree.Kernels.Avx2X8.prog, Keccaktree.Kernels.Avx2X8.rodata, Keccaktree.Kernels.Avx2X8.entry⟩),
   ("avx512vl_x4", ⟨x86Tool, Keccaktree.Kernels.Avx512vlX4.prog, Keccaktree.Kernels.Avx512vlX4.rodata, Keccaktree.Kernels.Avx512vlX4.entry⟩),
   ("avx512_x8d", ⟨x86Tool, Keccaktree.Kernels.Avx512X8d.prog, Keccaktree.Kernels.Avx512X8d.rodata, Keccaktree.Kernels.Avx512X8d.entry⟩),
   ("avx512_x9d", ⟨x86Tool, Keccaktree.Kernels.Avx512X9d.prog, Keccaktree.Kernels.Avx512X9d.rodata, Keccaktree.Kernels.Avx512X9d.entry⟩),
   ("avx512vl_x4d", ⟨x86Tool, Keccaktree.Kernels.Avx512vlX4d.prog, Keccaktree.Kernels.Avx512vlX4d.rodata, Keccaktree.Kernels.Avx512vlX4d.entry⟩),
   ("avx512_x8", ⟨x86Tool, Keccaktree.Kernels.Avx512X8.prog, Keccaktree.Kernels.Avx512X8.rodata, Keccaktree.Kernels.Avx512X8.entry⟩),
   ("neon_x2", ⟨armTool, Keccaktree.Kernels.NeonX2.prog, Keccaktree.Kernels.NeonX2.rodata, Keccaktree.Kernels.NeonX2.entry⟩),
   ("sha3_x2", ⟨armTool, Keccaktree.Kernels.Sha3X2.prog, Keccaktree.Kernels.Sha3X2.rodata, Keccaktree.Kernels.Sha3X2.entry⟩),
   ("sha3_x3", ⟨armTool, Keccaktree.Kernels.Sha3X3.prog, Keccaktree.Kernels.Sha3X3.rodata, Keccaktree.Kernels.Sha3X3.entry⟩),
   ("sha3_x3r", ⟨armTool, Keccaktree.Kernels.Sha3X3r.prog, Keccaktree.Kernels.Sha3X3r.rodata, Keccaktree.Kernels.Sha3X3r.entry⟩),
   ("sha3_x3u", ⟨armTool, Keccaktree.Kernels.Sha3X3u.prog, Keccaktree.Kernels.Sha3X3u.rodata, Keccaktree.Kernels.Sha3X3u.entry⟩),
   ("sha3_x3s", ⟨armTool, Keccaktree.Kernels.Sha3X3s.prog, Keccaktree.Kernels.Sha3X3s.rodata, Keccaktree.Kernels.Sha3X3s.entry⟩),
   ("scalar_x1", ⟨armTool, Keccaktree.Kernels.ScalarX1.prog, Keccaktree.Kernels.ScalarX1.rodata, Keccaktree.Kernels.ScalarX1.entry⟩),
   ("k320_x86_x1", ⟨{ x86Tool with k320 := true }, Keccaktree.Kernels.K320.X86X1.prog, Keccaktree.Kernels.K320.X86X1.rodata, Keccaktree.Kernels.K320.X86X1.entry⟩),
   ("k320_scalar_x1", ⟨{ armTool with k320 := true }, Keccaktree.Kernels.K320.ScalarX1.prog, Keccaktree.Kernels.K320.ScalarX1.rodata, Keccaktree.Kernels.K320.ScalarX1.entry⟩),
   ("k320_sha3_x2", ⟨{ armTool with k320 := true }, Keccaktree.Kernels.K320.Sha3X2.prog, Keccaktree.Kernels.K320.Sha3X2.rodata, Keccaktree.Kernels.K320.Sha3X2.entry⟩),
   ("k320_neon_x2", ⟨{ armTool with k320 := true }, Keccaktree.Kernels.K320.NeonX2.prog, Keccaktree.Kernels.K320.NeonX2.rodata, Keccaktree.Kernels.K320.NeonX2.entry⟩),
   ("k320_sha3_x3", ⟨{ armTool with k320 := true }, Keccaktree.Kernels.K320.Sha3X3.prog, Keccaktree.Kernels.K320.Sha3X3.rodata, Keccaktree.Kernels.K320.Sha3X3.entry⟩),
   ("k320_sha3_x3r", ⟨{ armTool with k320 := true }, Keccaktree.Kernels.K320.Sha3X3r.prog, Keccaktree.Kernels.K320.Sha3X3r.rodata, Keccaktree.Kernels.K320.Sha3X3r.entry⟩),
   ("k320_sha3_x3u", ⟨{ armTool with k320 := true }, Keccaktree.Kernels.K320.Sha3X3u.prog, Keccaktree.Kernels.K320.Sha3X3u.rodata, Keccaktree.Kernels.K320.Sha3X3u.entry⟩),
   ("k320_sha3_x3s", ⟨{ armTool with k320 := true }, Keccaktree.Kernels.K320.Sha3X3s.prog, Keccaktree.Kernels.K320.Sha3X3s.rodata, Keccaktree.Kernels.K320.Sha3X3s.entry⟩),
   ("k320_neon_x3", ⟨{ armTool with k320 := true }, Keccaktree.Kernels.K320.NeonX3.prog, Keccaktree.Kernels.K320.NeonX3.rodata, Keccaktree.Kernels.K320.NeonX3.entry⟩),
   ("k320_rv64_x1", ⟨{ riscvTool 2 with k320 := true }, Keccaktree.Kernels.K320.Rv64X1.prog, Keccaktree.Kernels.K320.Rv64X1.rodata, Keccaktree.Kernels.K320.Rv64X1.entry⟩),
   ("k320_zbb_x1", ⟨{ riscvTool 2 with k320 := true }, Keccaktree.Kernels.K320.ZbbX1.prog, Keccaktree.Kernels.K320.ZbbX1.rodata, Keccaktree.Kernels.K320.ZbbX1.entry⟩),
   ("k320_rvv_v2", ⟨{ riscvTool 2 with k320 := true }, Keccaktree.Kernels.K320.Rvv.prog, Keccaktree.Kernels.K320.Rvv.rodata, Keccaktree.Kernels.K320.Rvv.entry⟩),
   ("k320_rvv_v4", ⟨{ riscvTool 4 with k320 := true }, Keccaktree.Kernels.K320.Rvv.prog, Keccaktree.Kernels.K320.Rvv.rodata, Keccaktree.Kernels.K320.Rvv.entry⟩),
   ("k320_rvv_v8", ⟨{ riscvTool 8 with k320 := true }, Keccaktree.Kernels.K320.Rvv.prog, Keccaktree.Kernels.K320.Rvv.rodata, Keccaktree.Kernels.K320.Rvv.entry⟩),
   ("k320_rvv_zvkb_v2", ⟨{ riscvTool 2 with k320 := true }, Keccaktree.Kernels.K320.RvvZvkb.prog, Keccaktree.Kernels.K320.RvvZvkb.rodata, Keccaktree.Kernels.K320.RvvZvkb.entry⟩),
   ("k320_rvv_zvkb_v4", ⟨{ riscvTool 4 with k320 := true }, Keccaktree.Kernels.K320.RvvZvkb.prog, Keccaktree.Kernels.K320.RvvZvkb.rodata, Keccaktree.Kernels.K320.RvvZvkb.entry⟩),
   ("k320_rvv_zvkb_v8", ⟨{ riscvTool 8 with k320 := true }, Keccaktree.Kernels.K320.RvvZvkb.prog, Keccaktree.Kernels.K320.RvvZvkb.rodata, Keccaktree.Kernels.K320.RvvZvkb.entry⟩),
   ("rv64_x1", ⟨riscvTool 2, Keccaktree.Kernels.Rv64X1.prog, Keccaktree.Kernels.Rv64X1.rodata, Keccaktree.Kernels.Rv64X1.entry⟩),
   ("zbb_x1", ⟨riscvTool 2, Keccaktree.Kernels.ZbbX1.prog, Keccaktree.Kernels.ZbbX1.rodata, Keccaktree.Kernels.ZbbX1.entry⟩),
   ("rvv_v2", ⟨riscvTool 2, Keccaktree.Kernels.Rvv.prog, Keccaktree.Kernels.Rvv.rodata, Keccaktree.Kernels.Rvv.entry⟩),
   ("rvv_v4", ⟨riscvTool 4, Keccaktree.Kernels.Rvv.prog, Keccaktree.Kernels.Rvv.rodata, Keccaktree.Kernels.Rvv.entry⟩),
   ("rvv_v8", ⟨riscvTool 8, Keccaktree.Kernels.Rvv.prog, Keccaktree.Kernels.Rvv.rodata, Keccaktree.Kernels.Rvv.entry⟩),
   ("rvv_zvkb_v2", ⟨riscvTool 2, Keccaktree.Kernels.RvvZvkb.prog, Keccaktree.Kernels.RvvZvkb.rodata, Keccaktree.Kernels.RvvZvkb.entry⟩),
   ("rvv_zvkb_v4", ⟨riscvTool 4, Keccaktree.Kernels.RvvZvkb.prog, Keccaktree.Kernels.RvvZvkb.rodata, Keccaktree.Kernels.RvvZvkb.entry⟩),
   ("rvv_zvkb_v8", ⟨riscvTool 8, Keccaktree.Kernels.RvvZvkb.prog, Keccaktree.Kernels.RvvZvkb.rodata, Keccaktree.Kernels.RvvZvkb.entry⟩)]

/-- keccak320: expected digest word `w` of node `k` of the test message (80-byte nodes, 40-byte digests). -/
def expectWord320 (k w : Nat) : BitVec 64 :=
  Keccak.Spec.ld64 (fun i => Keccak.Spec.keccak320 80 (fun j => BitVec.ofNat 8 ((80 * k + j) * 7 + 3)) i) (8 * w)

def windows (count : Nat) (k320 : Bool := false) : List (Keccaktree.Asm.Region × Int × Int) :=
  if k320 then [(rStack, 131072 - 1024, 131072), (rInput, 0, 10 * count), (rOutput, 0, 5 * count)]
  else [(rStack, 131072 - 1024, 131072), (rInput, 0, 8 * count), (rOutput, 0, 4 * count)]

def main (args : List String) : IO UInt32 := do
  match args with
  | [cmd, k, a, b, c] =>
    match kernels.find? (·.1 == k) with
    | none => IO.eprintln s!"unknown kernel {k}"; return 1
    | some (_, K) =>
      -- `KT_MIS=mi,mo` (RISC-V): the buffers at byte offsets `mi`/`mo` of their regions (misaligned paths)
      let mis := ((← IO.getEnv "KT_MIS").getD "").splitOn "," |>.filterMap String.toNat?
      let T : IsaTool := { K.T with initState := fun input zero count entry =>
        match mis with
        | [mi, mo] => riscvMisalign mi mo (K.T.initState input zero count entry)
        | _ => K.T.initState input zero count entry }
      let prog : Array T.Instr := K.prog; let entry := K.entry
      -- `KT_PATCH=word:value,..`: override words of the constant image (the runtime-settable `.data`
      -- thresholds, e.g. avx2_x4's small-tail maximum, to explore the code paths of every setting)
      let patches := ((← IO.getEnv "KT_PATCH").getD "").splitOn "," |>.filterMap fun p =>
        match p.splitOn ":" with
        | [a, b] => (a.toNat?).bind fun i => (b.toNat?).map fun v => (i, v)
        | _ => none
      let rodata := patches.foldl (fun (r : Array (BitVec 64)) (i, v) => r.set! i (BitVec.ofNat 64 v)) K.rodata
      let count := a.toNat!
      match cmd with
      | "scan" => scan T prog rodata entry count b.toNat! c.toNat! (windows count T.k320); return 0
      | "checkslice" => checkSlice T prog rodata entry count b.toNat! c.toNat!; return 0
      | "slice" => sliceLit T prog rodata entry count b.toNat! c.toNat!; return 0
      | "probespec" => probeSpec count b.toNat!; return 0
      | "probe" => probe T prog rodata entry count b.toNat! c.toNat!; return 0
      | "scanregs" => scan T prog rodata entry count b.toNat! c.toNat! []; return 0
      | "scanmem" => scan T prog rodata entry count b.toNat! 0 (windows count T.k320); return 0
      | "matches" => matchesAt T prog rodata entry count b.toNat! c.toNat! (windows count T.k320); return 0
      | "paths" =>
        -- code-path inventory: for every count 0..a run the model on the test message (fuel b) and print the
        -- executed instruction indices, the halting state, the hand-over and which digests the kernel wrote
        for c in [0:count + 1] do
          let mut s : State (BitVec 64) := T.initState seqWord 0 c entry
          let mut pcs : Array Nat := #[]
          for _ in [0:b.toNat!] do
            if s.halted then break
            pcs := pcs.push s.pc
            s := T.step rodata prog s
          let oks := (List.range c).map fun n =>
            if T.k320 then (List.range 5).all fun w => s.mem rOutput (Int.ofNat (5 * n + w)) == expectWord320 n w
            else (List.range 4).all fun w => s.mem rOutput (Int.ofNat (4 * n + w)) == expectWord n w
          IO.println s!"COUNT {c} halted={s.halted} err={s.err} tail={s.tail} rem={T.countOf s} steps={pcs.size} gd={s.gd.toList.map hex} ok={oks}"
          IO.println s!"PATH {c} {pcs.toList}"
        return 0
      | "run" =>
        -- pure execution speed: step the model `n` times, no matching
        let mut r := Run.init T rodata (randInput 1) count entry
        for _ in [0:b.toNat!] do
          if r.s.halted then break
          r := r.step T prog
        IO.println s!"pc={r.s.pc} halted={r.s.halted} err={r.s.err}"; return 0
      | _ => IO.eprintln "unknown command"; return 1
  | _ => IO.eprintln "usage: kttool scan|matches|slice|checkslice|run <kernel> <count> <n> <lanes>"; return 1
