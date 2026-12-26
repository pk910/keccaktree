import Keccaktree.Proof
import Keccaktree.Spec320
import Keccaktree.Generic320
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
/-!
# The portable C keccak320 kernel computes keccak320 (SHAKE256, 40 bytes)

`keccak320_node` shares the round macro and the round sequence with `keccak256_node`, so the
permutation is `Proof.permC_spec`; what is new is the absorbed block (80 data bytes, the SHAKE
domain byte, the final bit) and the five stored lanes.
-/
namespace Keccaktree.Proof
open Keccaktree.Generic
open Keccak
open Keccak.Spec (State)
open Keccaktree.Asm.X86 (L)

theorem absorbC320_spec (input : Nat → BitVec 8) :
    toS (absorbC320 input) =
      Spec.absorb ⟨fun _ _ => 0#64⟩ (fun i => Spec.paddedDs 0x1f#8 80 input (136 * 0 + i)) := by
  apply ext25
  lane_unfold absorbC320, Generic.ld64, Spec.absorb, Spec.paddedDs, Spec.paddedLen, Spec.ld64, L
  repeat' apply And.intro
  all_goals bv_decide

/-- The digest bytes of `nodeC320` are the little-endian bytes of lanes 0..4 of the represented state. -/
theorem nodeC320_eq (input : Nat → BitVec 8) (j : Fin 40) :
    (nodeC320 input)[j] = st64 ((uncompl (roundC (loopC 1 (roundC (absorbC320 input) (Generic.RC 0)) 11) (Generic.RC 23)))[j.val / 8]'(by omega)) (j.val % 8) := by
  simp only [nodeC320, Fin.getElem_fin, Vector.getElem_ofFn]
  generalize roundC (loopC 1 (roundC (absorbC320 input) (Generic.RC 0)) 11) (Generic.RC 23) = a
  rcases j with ⟨j, hj⟩
  simp only [uncompl, Vector.getElem_ofFn, complLane]
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ => rfl
  | 24, _ | 25, _ | 26, _ | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ => rfl
  | 32, _ | 33, _ | 34, _ | 35, _ | 36, _ | 37, _ | 38, _ | 39, _ => rfl
  | _ + 40, h => exact absurd h (by omega)

/-- **The C node path is keccak320.**  For every 80-byte node and every digest byte `j < 40`,
`keccaktree_keccak320_generic` stores byte `j` of SHAKE256(node). -/
theorem nodeC320_spec (input : Nat → BitVec 8) (j : Fin 40) :
    (nodeC320 input)[j] = Spec.keccak320 80 input j := by
  rw [nodeC320_eq, toState_lane _ (j.val / 8) (by omega), st64_eq]
  have h1 := permC_spec (absorbC320 input)
  have h2 := absorbC320_spec input
  simp only [toS] at h1 h2
  rw [h1, h2]
  simp only [Spec.keccak320, Spec.shake256, Spec.paddedLen, Spec.absorbBlocks, Spec.squeezeByte,
    Nat.reduceDiv, Nat.reduceAdd, Nat.reduceMul]

/-- **The C batch contract.**  `keccaktree_keccak320_generic(output, input, count)` writes, for
every `k < count`, `keccak320(input[80k … 80k+79])` to `output[40k … 40k+39]`. -/
theorem hashC320_spec (input : Nat → BitVec 8) (k : Nat) (j : Fin 40) :
    (hashC320 input k)[j] = Spec.keccak320 80 (fun i => input (80 * k + i)) j :=
  nodeC320_spec _ j

/-! ## The Go kernel -/

/-- The node of a chunk pair as one 80-byte input. -/
def pairInput320 (l r : Nat → BitVec 8) (i : Nat) : BitVec 8 := if i < 40 then l i else r (i - 40)

theorem absorbGo320_eq (l r : Nat → BitVec 8) : absorbGo320 l r = absorbC320 (pairInput320 l r) := by
  simp only [absorbGo320, absorbC320, pairInput320, Generic.ld64, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT,
    ↓reduceIte, Nat.add_zero, Nat.lt_irrefl, Nat.sub_self]

/-- **The Go node path is keccak320.** -/
theorem nodeGo320_spec (l r : Nat → BitVec 8) (j : Fin 40) :
    (nodeGo320 l r)[j] = Spec.keccak320 80 (pairInput320 l r) j := by
  rw [← nodeC320_spec]
  simp only [nodeGo320, nodeC320, Fin.getElem_fin, Vector.getElem_ofFn, absorbGo320_eq, roundGoAE_eq, loopGo_eq,
    round23Go_eq _ 0 (by omega), round23Go_eq _ 1 (by omega), round23Go_eq _ 2 (by omega),
    round23Go_eq _ 3 (by omega), round23Go_eq _ 4 (by omega)]

/-- **The Go batch contract.**  `keccak320_1_generic(digests, chunks)`: digest `i` is
`keccak320(chunks[2i] || chunks[2i+1])`. -/
theorem hashGo320_spec (chunks : Nat → Nat → BitVec 8) (i : Nat) (j : Fin 40) :
    (hashGo320 chunks i)[j] = Spec.keccak320 80 (pairInput320 (chunks (2 * i)) (chunks (2 * i + 1))) j :=
  nodeGo320_spec _ _ j

end Keccaktree.Proof
