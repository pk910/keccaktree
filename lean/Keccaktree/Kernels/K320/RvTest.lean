import Keccaktree.Asm.Riscv
import Keccaktree.Spec320
/-!
# Executing the RISC-V keccak320 twins on test vectors

`check320 vlmax prog rodata entry count mi mo` runs a twin in the instruction model on `count` 80-byte
nodes of the test message (byte `i` is `7 i + 3`), with the input at byte offset `mi` of its region and
the output at byte offset `mo` (`mi = mo = 0`: the aligned call), and compares every digest byte with
`Spec.keccak320 80` of its node; the output bytes before `mo` and the 16 bytes after the last digest
must be untouched.  Result: `(digests right ∧ halted, model error, instructions executed)`.
A sanity check of the model and of the import (as `Kernels/Rv64X1/Test.lean` for keccak256), not a proof.
-/
namespace Keccaktree.Kernels.K320.RvTest
open Keccaktree.Asm
open Keccaktree.Asm.X86 (State rInput rOutput)

def msgByte (i : Nat) : BitVec 8 := BitVec.ofNat 8 (i * 7 + 3)

/-- Byte `b` of a region whose words are `m`. -/
def memByte (m : Int → BitVec 64) (b : Nat) : BitVec 8 := ((m (Int.ofNat (b / 8))) >>> (8 * (b % 8))).truncate 8

def check320 (vlmax : Nat) (prog : Array Riscv.Instr) (rodata : Array (BitVec 64)) (entry count : Nat) (mi mo : Nat := 0) :
    Bool × Bool × Nat :=
  let inWord : Int → BitVec 64 := fun q => if q < 0 then 0 else
    Keccak.Spec.ld64 (fun i => if i < mi then 0 else msgByte (i - mi)) (8 * q.toNat)
  let s0 : State (BitVec 64) := Riscv.initState inWord 0 count entry
  let s0 := { s0 with gd := (s0.gd.setIfInBounds 10 (LaneOps.ptr ⟨rOutput, mo⟩)).setIfInBounds 11 (LaneOps.ptr ⟨rInput, mi⟩) }
  let (s, tr) := Riscv.run vlmax rodata prog 400000 s0
  let exp : List (BitVec 8) := (List.range count).flatMap fun k =>
    (List.range 40).map fun j => Keccak.Spec.keccak320 80 (fun i => msgByte (80 * k + i)) j
  let got := (List.range (40 * count)).map fun b => memByte (s.mem rOutput) (mo + b)
  let clean := (List.range mo).all (fun b => memByte (s.mem rOutput) b == 0) &&
    (List.range 16).all fun b => memByte (s.mem rOutput) (mo + 40 * count + b) == 0
  (got == exp && clean && s.halted, s.err, tr.length)

end Keccaktree.Kernels.K320.RvTest
