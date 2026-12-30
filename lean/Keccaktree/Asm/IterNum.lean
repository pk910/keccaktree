import Keccaktree.Asm.Iter
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
/-!
# Data lanes with number leaves held as region-0 pointers

`SliceCert.data` (Asm/Iter.lean) reads a data lane of a relocated run for a tree without pointer leaves
(`E.noPtr`).  A scalar kernel that zeroes a lane with `xor r, r` (the keccak320 twins of x86_x1 and of the
scalar node of avx2_x5/x6/x9/x10: lanes 11..24 of the absorbed state) has the number 0 in its trees as the
pointer `⟨0, 0⟩` of region 0, the model's representation of a number in a general register.  A relocation
does not move region 0 (`Reloc.ok`), so such a leaf evaluates to the same word at every relocated position:
`SliceCert.data'` is `SliceCert.data` for trees whose pointer leaves are all of region 0 (`E.numPtr`).

Additive: nothing here changes a definition of the core; `Iter.lean` and `Reloc.lean` are untouched.
-/
namespace Keccaktree.Asm
open X86

/-- An expression whose pointer leaves are all numbers (region 0). -/
def E.numPtr : E → Bool
  | .var _ => true
  | .const _ => true
  | .ptr a => a.region == 0
  | .xor a b | .and a b | .or a b | .add a b => a.numPtr && b.numPtr
  | .not a | .shl a _ | .shr a _ | .rol a _ => a.numPtr
  | .ternlog _ a b c => a.numPtr && b.numPtr && c.numPtr

theorem E.evalP_numPtr (pt pt' : Addr → BitVec 64) (env : Nat → BitVec 64) (e : E)
    (hp : ∀ a : Addr, a.region = 0 → pt a = pt' a) (h : e.numPtr = true) :
    E.evalP pt env e = E.evalP pt' env e := by
  induction e <;> simp_all [E.evalP, E.numPtr]

/-- The lanes of a relocated run whose pointer leaves are numbers are the original lanes read at the
shifted variables (`E.eval_reloc_noPtr` for `numPtr`; needs `ρ.ok`: region 0 does not move). -/
theorem E.eval_reloc_numPtr (ρ : Reloc) (hρ : ρ.ok) (env : Nat → BitVec 64) (e : E) (h : e.numPtr = true) :
    E.eval env (e.reloc ρ) = E.eval (fun i => env (ρ.var i)) e := by
  rw [E.eval_reloc, E.eval_eq_evalP]
  exact E.evalP_numPtr _ _ _ e (fun a ha => by rw [Reloc.addr_region0 ρ hρ a ha]) h

namespace SliceCert
variable {isa : Isa} {R : isa.Relocatable} {rodata : Array (BitVec 64)} {prog : Array isa.Instr} {B : Int}
variable (C : SliceCert isa R rodata prog B)

/-- `SliceCert.data` for locations whose trees carry only number pointers (region 0). -/
theorem data' (ρ : Reloc) (hρ : ρ.ok) (S : State (BitVec 64)) (v : Nat) (hv : (readVar C.res v).numPtr = true) :
    envOf (mapState (E.eval (envOf S)) (relocState ρ C.res)) (ρ.var v) =
      E.eval (fun i => envOf S (ρ.var i)) (readVar C.res v) := by
  rw [envOf_mapState, readVar_relocState_var, E.eval_reloc_numPtr ρ hρ _ _ hv]

end SliceCert
end Keccaktree.Asm
