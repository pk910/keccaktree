import Keccaktree.Asm.Tools
import Keccaktree.Kernels.Win.X86X1.Program
import Keccaktree.Kernels.Win.Avx2X2.Program
import Keccaktree.Kernels.Win.Avx512vlX4.Program
import Keccaktree.Kernels.Win.Avx512vlX4d.Program
import Keccaktree.Kernels.Win.Avx2X4.Program
import Keccaktree.Kernels.Win.Avx2X5.Program
import Keccaktree.Kernels.Win.Avx512X8.Program
import Keccaktree.Kernels.Win.Avx512X8d.Program
import Keccaktree.Kernels.Win.Avx2X6.Program
import Keccaktree.Kernels.Win.Avx2X8.Program
import Keccaktree.Kernels.Win.Avx512X9.Program
import Keccaktree.Kernels.Win.Avx512X9d.Program
import Keccaktree.Kernels.Win.Avx2X9.Program
import Keccaktree.Kernels.Win.Avx2X10.Program
import Keccaktree.Kernels.Win.Avx2Hybrid.Program
/-! `callee`: a model-execution test of the Win64 callee-saved registers of the kernels of
`lib/windows_amd64` (not a proof; the kernel theorems do not state register preservation).

    callee <kernel> <maxcount> <fuel>

For every count `0..maxcount` the model runs the kernel from the Win64 entry state (`rcx` = output,
`rdx` = input, `r8` = count) with distinct words in `rbx`, `rbp`, `rsi`, `rdi`, `r12`–`r15` and in all
eight lanes of `xmm6`–`xmm15` (as `ymm`/`zmm`), until it halts (`ret` at depth 0 or a tail call), and
compares `rbx`, `rbp`, `rsi`, `rdi`, `r12`–`r15`, `rsp` and lanes 0–1 (the low 128 bits) of
`xmm6`–`xmm15` with their entry values.  One line per count; `BAD` lists what differs. -/
open Keccaktree.Asm.X86 Keccaktree.Asm.X86.Tools

def kernels : List (String × Array Instr × Array (BitVec 64) × Nat) :=
  [("x86_x1", Keccaktree.Kernels.Win.X86X1.prog, Keccaktree.Kernels.Win.X86X1.rodata, Keccaktree.Kernels.Win.X86X1.entry),
   ("avx2_x2", Keccaktree.Kernels.Win.Avx2X2.prog, Keccaktree.Kernels.Win.Avx2X2.rodata, Keccaktree.Kernels.Win.Avx2X2.entry),
   ("avx512vl_x4", Keccaktree.Kernels.Win.Avx512vlX4.prog, Keccaktree.Kernels.Win.Avx512vlX4.rodata, Keccaktree.Kernels.Win.Avx512vlX4.entry),
   ("avx512vl_x4d", Keccaktree.Kernels.Win.Avx512vlX4d.prog, Keccaktree.Kernels.Win.Avx512vlX4d.rodata, Keccaktree.Kernels.Win.Avx512vlX4d.entry),
   ("avx2_x4", Keccaktree.Kernels.Win.Avx2X4.prog, Keccaktree.Kernels.Win.Avx2X4.rodata, Keccaktree.Kernels.Win.Avx2X4.entry),
   ("avx2_x5", Keccaktree.Kernels.Win.Avx2X5.prog, Keccaktree.Kernels.Win.Avx2X5.rodata, Keccaktree.Kernels.Win.Avx2X5.entry),
   ("avx512_x8", Keccaktree.Kernels.Win.Avx512X8.prog, Keccaktree.Kernels.Win.Avx512X8.rodata, Keccaktree.Kernels.Win.Avx512X8.entry),
   ("avx512_x8d", Keccaktree.Kernels.Win.Avx512X8d.prog, Keccaktree.Kernels.Win.Avx512X8d.rodata, Keccaktree.Kernels.Win.Avx512X8d.entry),
   ("avx2_x6", Keccaktree.Kernels.Win.Avx2X6.prog, Keccaktree.Kernels.Win.Avx2X6.rodata, Keccaktree.Kernels.Win.Avx2X6.entry),
   ("avx2_x8", Keccaktree.Kernels.Win.Avx2X8.prog, Keccaktree.Kernels.Win.Avx2X8.rodata, Keccaktree.Kernels.Win.Avx2X8.entry),
   ("avx512_x9", Keccaktree.Kernels.Win.Avx512X9.prog, Keccaktree.Kernels.Win.Avx512X9.rodata, Keccaktree.Kernels.Win.Avx512X9.entry),
   ("avx512_x9d", Keccaktree.Kernels.Win.Avx512X9d.prog, Keccaktree.Kernels.Win.Avx512X9d.rodata, Keccaktree.Kernels.Win.Avx512X9d.entry),
   ("avx2_x9", Keccaktree.Kernels.Win.Avx2X9.prog, Keccaktree.Kernels.Win.Avx2X9.rodata, Keccaktree.Kernels.Win.Avx2X9.entry),
   ("avx2_x10", Keccaktree.Kernels.Win.Avx2X10.prog, Keccaktree.Kernels.Win.Avx2X10.rodata, Keccaktree.Kernels.Win.Avx2X10.entry),
   ("avx2_hybrid", Keccaktree.Kernels.Win.Avx2Hybrid.prog, Keccaktree.Kernels.Win.Avx2Hybrid.rodata, Keccaktree.Kernels.Win.Avx2Hybrid.entry)]

def saved : List Nat := [3, 5, 6, 7, 12, 13, 14, 15]

def winInit (count entry : Nat) : State (BitVec 64) :=
  let s := initState (α := BitVec 64) seqWord 0 count entry
  let g : Vector Keccaktree.Asm.Addr 32 :=
    ((((Vector.replicate 32 (⟨0, 0⟩ : Keccaktree.Asm.Addr)).set 1 ⟨rOutput, 0⟩).set 2 ⟨rInput, 0⟩).set 8 ⟨0, count⟩).set 4 ⟨rStack, 1 <<< 20⟩
  let gd0 : Vector (BitVec 64) 32 := Vector.ofFn fun n : Fin 32 => Keccaktree.Asm.LaneOps.ptr g[n]
  let gd := saved.foldl (fun (v : Vector (BitVec 64) 32) n => v.setIfInBounds n (BitVec.ofNat 64 (0x5a5a0000 + n))) gd0
  let v := (List.range 10).foldl (fun (v : Vector (Vector (BitVec 64) 8) 32) i =>
    v.setIfInBounds (6 + i) (Vector.ofFn fun l : Fin 8 => BitVec.ofNat 64 (0xc0de0000 + 256 * (6 + i) + l.val))) s.v
  { s with gd := gd, v := v }

def main (args : List String) : IO UInt32 := do
  match args with
  | [k, a, b] =>
    match kernels.find? (·.1 == k) with
    | none => IO.eprintln s!"unknown kernel {k}"; return 1
    | some (_, prog, rodata, entry) =>
      let mut nbad := 0
      for c in [0:a.toNat! + 1] do
        let s0 := winInit c entry
        let mut s := s0
        let mut n := 0
        for _ in [0:b.toNat!] do
          if s.halted then break
          s := exec rodata (prog.getD s.pc .nop) s
          n := n + 1
        let gbad := (4 :: saved).filter fun r => s.gd.getD r 0 != s0.gd.getD r 0
        let xbad := (List.range 10).filterMap fun i =>
          if (List.range 2).any fun l => (s.v.getD (6 + i) (Vector.replicate 8 0)).getD l 0 != (s0.v.getD (6 + i) (Vector.replicate 8 0)).getD l 0
          then some (6 + i) else none
        let ok := gbad.isEmpty && xbad.isEmpty && s.halted && !s.err
        if !ok then nbad := nbad + 1
        IO.println s!"{k} count {c} steps={n} halted={s.halted} err={s.err} tail={s.tail} {if ok then "OK" else "BAD"} gpr={gbad} xmm={xbad}"
      IO.println s!"{k}: counts 0..{a}: {nbad} bad"
      return (if nbad == 0 then 0 else 2)
  | _ => IO.eprintln "usage: callee <kernel> <maxcount> <fuel>"; return 1
