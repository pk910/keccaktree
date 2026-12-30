import Keccaktree.Asm.Node
import Keccaktree.Spec320
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
/-!
keccak320: the specification state of one 80-byte node given as 10 little-endian words (as the
kernels load it), and what its lanes are: the words in lanes 0..9, the SHAKE domain byte `0x1f` in
lane 10, the final padding bit in lane 16, zero elsewhere.  The 80-byte analogue of `Asm/Node.lean`
(which is unchanged); `nodeBytes`, `squeezeByte_eq` and `L` are shared.
-/
namespace Keccaktree.Asm.X86
open Keccak

/-- The sponge state after absorbing the padded 80-byte node. -/
def absorbNode320 (w : Nat → BitVec 64) : Spec.State :=
  Spec.absorb ⟨fun _ _ => 0#64⟩ (fun i => Spec.paddedDs 0x1f#8 80 (nodeBytes w) (136 * 0 + i))

/-- keccak320 of the node, as `Spec.keccak320` sees it. -/
theorem absorbNode320_keccak (w : Nat → BitVec 64) :
    Spec.keccak320 80 (nodeBytes w) = Spec.squeezeByte (Spec.keccakF (absorbNode320 w)) := by
  simp only [Spec.keccak320, Spec.shake256, Spec.paddedLen, Spec.absorbBlocks, absorbNode320, Nat.reduceDiv,
    Nat.reduceAdd, Nat.reduceMul]

macro "lane_simp_node320" : tactic =>
  `(tactic| simp +decide only [L, absorbNode320, Spec.absorb, Spec.paddedDs, Spec.paddedLen, Spec.ld64, nodeBytes,
      Fin.isValue, Keccaktree.Proof.Fin.val_lit0, Keccaktree.Proof.Fin.val_lit1, Keccaktree.Proof.Fin.val_lit2, Keccaktree.Proof.Fin.val_lit3, Keccaktree.Proof.Fin.val_lit4,
      Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, Nat.reduceEqDiff])

theorem absorbNode320_lane0 (w) : L (absorbNode320 w) 0 = w 0 := by lane_simp_node320; bv_decide
theorem absorbNode320_lane1 (w) : L (absorbNode320 w) 1 = w 1 := by lane_simp_node320; bv_decide
theorem absorbNode320_lane2 (w) : L (absorbNode320 w) 2 = w 2 := by lane_simp_node320; bv_decide
theorem absorbNode320_lane3 (w) : L (absorbNode320 w) 3 = w 3 := by lane_simp_node320; bv_decide
theorem absorbNode320_lane4 (w) : L (absorbNode320 w) 4 = w 4 := by lane_simp_node320; bv_decide
theorem absorbNode320_lane5 (w) : L (absorbNode320 w) 5 = w 5 := by lane_simp_node320; bv_decide
theorem absorbNode320_lane6 (w) : L (absorbNode320 w) 6 = w 6 := by lane_simp_node320; bv_decide
theorem absorbNode320_lane7 (w) : L (absorbNode320 w) 7 = w 7 := by lane_simp_node320; bv_decide
theorem absorbNode320_lane8 (w) : L (absorbNode320 w) 8 = w 8 := by lane_simp_node320; bv_decide
theorem absorbNode320_lane9 (w) : L (absorbNode320 w) 9 = w 9 := by lane_simp_node320; bv_decide
theorem absorbNode320_lane10 (w) : L (absorbNode320 w) 10 = 0x1f#64 := by lane_simp_node320; bv_decide
theorem absorbNode320_lane11 (w) : L (absorbNode320 w) 11 = 0#64 := by lane_simp_node320; bv_decide
theorem absorbNode320_lane12 (w) : L (absorbNode320 w) 12 = 0#64 := by lane_simp_node320; bv_decide
theorem absorbNode320_lane13 (w) : L (absorbNode320 w) 13 = 0#64 := by lane_simp_node320; bv_decide
theorem absorbNode320_lane14 (w) : L (absorbNode320 w) 14 = 0#64 := by lane_simp_node320; bv_decide
theorem absorbNode320_lane15 (w) : L (absorbNode320 w) 15 = 0#64 := by lane_simp_node320; bv_decide
theorem absorbNode320_lane16 (w) : L (absorbNode320 w) 16 = 0x8000000000000000#64 := by lane_simp_node320; bv_decide
theorem absorbNode320_lane17 (w) : L (absorbNode320 w) 17 = 0#64 := by lane_simp_node320; bv_decide
theorem absorbNode320_lane18 (w) : L (absorbNode320 w) 18 = 0#64 := by lane_simp_node320; bv_decide
theorem absorbNode320_lane19 (w) : L (absorbNode320 w) 19 = 0#64 := by lane_simp_node320; bv_decide
theorem absorbNode320_lane20 (w) : L (absorbNode320 w) 20 = 0#64 := by lane_simp_node320; bv_decide
theorem absorbNode320_lane21 (w) : L (absorbNode320 w) 21 = 0#64 := by lane_simp_node320; bv_decide
theorem absorbNode320_lane22 (w) : L (absorbNode320 w) 22 = 0#64 := by lane_simp_node320; bv_decide
theorem absorbNode320_lane23 (w) : L (absorbNode320 w) 23 = 0#64 := by lane_simp_node320; bv_decide
theorem absorbNode320_lane24 (w) : L (absorbNode320 w) 24 = 0#64 := by lane_simp_node320; bv_decide

theorem absorbNode320_zero (w) (k : Nat) (hk : 10 < k ∧ k < 25 ∧ k ≠ 16) : L (absorbNode320 w) k = 0#64 :=
  match k, hk with
  | 11, _ => absorbNode320_lane11 w
  | 12, _ => absorbNode320_lane12 w
  | 13, _ => absorbNode320_lane13 w
  | 14, _ => absorbNode320_lane14 w
  | 15, _ => absorbNode320_lane15 w
  | 17, _ => absorbNode320_lane17 w
  | 18, _ => absorbNode320_lane18 w
  | 19, _ => absorbNode320_lane19 w
  | 20, _ => absorbNode320_lane20 w
  | 21, _ => absorbNode320_lane21 w
  | 22, _ => absorbNode320_lane22 w
  | 23, _ => absorbNode320_lane23 w
  | 24, _ => absorbNode320_lane24 w
  | 16, h => absurd rfl h.2.2
  | k + 25, h => absurd h.2.1 (by omega)
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h | 8, h | 9, h | 10, h => absurd h.1 (by omega)

end Keccaktree.Asm.X86
