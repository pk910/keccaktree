import Keccaktree.Asm.Arm
import Keccaktree.Asm.Exec
import Keccaktree.Spec320
/-!
Executable harness for the keccak320 twins of the AArch64 kernels (80-byte nodes, 40-byte digests):
the analogue of `Arm.check` (`Asm/Arm.lean`).  The model runs a kernel on `count` nodes of the test
message and the output region is compared with `Spec.keccak320`.  Tests only; no proof uses this file.
-/
namespace Keccaktree.Kernels.K320
open Keccaktree.Asm Keccaktree.Asm.X86

/-- Expected digest word `w < 5` of the 80-byte node `k` of the test message (byte `i` = `7 i + 3`). -/
def expectWord320 (k w : Nat) : BitVec 64 :=
  Keccak.Spec.ld64 (fun i => Keccak.Spec.keccak320 80 (fun j => BitVec.ofNat 8 ((80 * k + j) * 7 + 3)) i) (8 * w)

/-- Run the kernel on `count` nodes; `(ok, err, instructions, tail)`.  `ok`: the `5 * done` digest words
the kernel itself wrote are the specification's, the word after them is untouched, and on a tail call
the handed-over pointers are at node `done`. -/
def check320 (prog : Array Arm.Instr) (rodata : Array (BitVec 64)) (entry : Nat) (count : Nat) :
    Bool × Bool × Nat × Option String :=
  let s0 : State (BitVec 64) := Arm.initState seqWord 0 count entry
  let (s, tr) := Arm.run rodata prog 400000 s0
  let done := match s.tail with
    | none => count
    | some _ => count - ((Arm.gx s 2).getD ⟨0, 0⟩).off.toNat
  let outs := (List.range (5 * done)).map fun (q : Nat) => s.mem rOutput (Int.ofNat q)
  let exp := (List.range (5 * done)).map fun q => expectWord320 (q / 5) (q % 5)
  let handover := match s.tail with
    | none => true
    | some _ => Arm.gx s 1 == some ⟨rInput, 80 * done⟩ && Arm.gx s 0 == some ⟨rOutput, 40 * done⟩
  (outs == exp && handover && s.mem rOutput (Int.ofNat (5 * done)) == 0, s.err, tr.length, s.tail)

end Keccaktree.Kernels.K320
