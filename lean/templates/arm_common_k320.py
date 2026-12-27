"""Shared pieces of the AArch64 all-count theorems (rendered by gen_all_arm.py).

`k320=True`: the keccak320 twins (ten input words, five digest words per node, `absorbNode320`)."""


def inv0(name, mod, n, k320=False):
    """`<mod>.Inv0` at node offset `m`: the input words of nodes m..m+n-1 and their constant lanes."""
    WI, AB = (10, 'absorbNode320') if k320 else (8, 'absorbNode')
    consts = ', '.join(f'{AB}_lane{k} _' for _ in range(n) for k in range(WI, 25))
    q = ', '.join('?_' for _ in range(WI * n))
    more = f', {AB}_lane8,\n      {AB}_lane9' if k320 else ''
    return f'''set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- `{mod}`'s input invariant at node `m`, from the message. -/
theorem {name} (input : Int → BitVec 64) (S : State (BitVec 64)) (m : Nat) (hin : ∀ q, S.mem rInput q = input q) :
    {mod}.Inv0 (fun i => envOf S ((rho m).var i)) (fun j => {AB} (nodeWords input (m + j.val))) := by
  have key : ∀ q : Int, envOf S ((rho m).var (memVar rInput q)) = input (q + {WI} * (m : Int)) := by
    intro q; rw [rho_var_in, envOf_mem, hin]
  refine ⟨{q}, {consts}⟩
  all_goals
    show envOf S ((rho m).var (memVar rInput _)) = _
    rw [key]
    simp only [specQuantity, specQuantity0, specQuantityCol, Nat.reduceLT, ↓reduceIte, Nat.reduceSub, Nat.reduceDiv,
      Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul, {AB}_lane0, {AB}_lane1, {AB}_lane2,
      {AB}_lane3, {AB}_lane4, {AB}_lane5, {AB}_lane6, {AB}_lane7{more}, nodeWords, rotl0]
    congr 1
    simp only [Int.ofNat_eq_coe, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    omega

'''


def digest(name, mod, n, j, K, k320=False):
    """node `j` of `<mod>`'s output invariant at node offset `m` is the digest of node `m + j`"""
    WO, AB = (5, 'absorbNode320') if k320 else (4, 'absorbNode')
    hs = ', '.join(f'h{i}' for i in range(WO * n))
    pat = ' | '.join(['_'] * WO + ['w'])
    cases = ''
    for w in range(WO):
        cases += f'''    · have := h{WO * j + w}; simp only [specQuantity, specQuantity0, specQuantityCol, Nat.reduceLT, ↓reduceIte, Nat.reduceSub,
        Nat.reduceDiv, Nat.reduceMod, Nat.reduceAdd, Nat.reduceMul, rotl0] at this; exact this
'''
    return f'''set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Node `{j}` of `{mod}`'s output invariant at node `m` is the digest of node `m + {j}`. -/
theorem {name} (input : Int → BitVec 64) (S : State (BitVec 64)) (m : Nat)
    (h : {mod}.Inv{K} (fun i => envOf S ((rho m).var i)) ({mod}.AAt (fun j => {AB} (nodeWords input (m + j.val))) {K})) :
    Digest input S (m + {j}) := by
  have key : ∀ w : Nat, envOf S ((rho m).var (memVar rOutput (Int.ofNat ({WO} * {j} + w)))) = S.mem rOutput (Int.ofNat ({WO} * (m + {j}) + w)) := by
    intro w; rw [rho_var_out, envOf_mem]; congr 1; simp only [Int.ofNat_eq_coe]; omega
  obtain ⟨{hs}⟩ := h
  have hw : ∀ w : Nat, w < {WO} → S.mem rOutput (Int.ofNat ({WO} * (m + {j}) + w)) =
      L ({mod}.AAt (fun j => {AB} (nodeWords input (m + j.val))) {K} ⟨{j}, by decide⟩) w := by
    intro w hw
    rw [← key w]
    rcases w with {pat}
{cases}    · omega
  intro w i hw' hi
  have hr : {mod}.AAt (fun j => {AB} (nodeWords input (m + j.val))) {K} ⟨{j}, by decide⟩ =
      Spec.rounds 24 ({AB} (nodeWords input (m + {j}))) := {mod}.aat_{j} _
  rw [hw w hw', hr, {AB}_keccak, squeezeByte_eq]
  have e1 : (8 * w + i) / 8 = w := by omega
  have e2 : (8 * w + i) % 8 = i := by omega
  rw [e1, e2]
  simp only [Spec.keccakF, Fin.val_mk]

'''


def entry_struct(k320=False):
    return f'''/-- The state with the flags of the closed control state `sc` (the flags a segment was recorded with). -/
@[reducible] def norm (S sc : State (BitVec 64)) : State (BitVec 64) := S.withFlags sc.zf sc.cf sc.nf sc.vf

/-- The entry state of a call (AAPCS64, any flags): `Arm.Entry`. -/
abbrev Entry := {'K320.' if k320 else ''}Arm.Entry

theorem wf_num (c : Int) (h0 : 0 ≤ c) (h1 : c ≤ 18014398509481984) : (⟨0, c⟩ : Addr).wf := by
  show 0 ≤ c ∧ c < 2 ^ 55
  rw [show (2 : Int) ^ 55 = 36028797018963968 from rfl]; constructor <;> omega

'''
