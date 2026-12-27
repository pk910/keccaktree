import Keccaktree.Asm.RiscvSteps
import Keccaktree.Asm.RiscvChoice
import Keccaktree.Asm.Node
import Keccaktree.Asm.K320.Node
import Keccaktree.Asm.K320.Nodes
import Keccaktree.Asm.K320.LibRv
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
/-!
# Shared definitions of the keccak320 RVV all-count theorems

The keccak320 analogue of `Kernels/RiscvCommon.lean` for the RVV twins (a file of its own, so that it
does not collide with the scalar twins' copy): relocation by whole nodes is `K320.Nodes.rho` (80 input
bytes and 40 output bytes per node), the digest predicate is the library's (`K320.LibX86.Digest input S n`:
output words `5n..5n+4` hold keccak320 of input node `n`).  New here (literal 80/40-byte analogues):

* `rho_const`, `digest_of`, `env_in`, `env_out`   ← `RiscvCommon.{rho_const, digest_of, env_in, env_out}`
* `align_zero`                                     ← `Riscv.align_zero` (`Asm/RiscvSteps.lean`)
* `NormThmRvCh`, `mkKernelRvCh`, `lib_rv_ch`       ← `LibRv.{NormThmRvCh, mkKernelRvCh, lib_rv_ch}` (`Asm/RiscvChoice.lean`)
-/
namespace Keccaktree.Kernels.K320.RvvBase
open Keccaktree.Asm Keccaktree.Asm.X86 Keccaktree.Proof Keccak

-- Relocation by whole nodes (80 / 40 bytes) and its lemmas: the statement layer's.
export Keccaktree.Asm.K320.Nodes (rho rho_δ rho_ok rho_within rho_wshift_in rho_wshift_out rho_wshift_stack rho_add
  rho_var_stack rho_var_in rho_var_out reloc_ptr_stack reloc_ptr_in reloc_ptr_out digest_congr)

theorem rho_const (m : Nat) (w : BitVec 64) : E.reloc (rho m) (.const w) = .const w := rfl

-- The digest predicate and node words of the library (`LibX86.Digest`, shared by every ISA).
export Keccaktree.Asm.K320.LibX86 (nodeWords Digest digest_local)

/-- The digest of node `m` from its five output lanes after the 24 rounds. -/
theorem digest_of (input : Int → BitVec 64) (S : State (BitVec 64)) (m : Nat)
    (hw : ∀ w : Nat, w < 5 → S.mem rOutput (Int.ofNat (5 * m + w)) = L (Spec.rounds 24 (absorbNode320 (nodeWords input m))) w) :
    Digest input S m := by
  intro w i hw' hi
  rw [hw w hw', absorbNode320_keccak, squeezeByte_eq]
  have e1 : (8 * w + i) / 8 = w := by omega
  have e2 : (8 * w + i) % 8 = i := by omega
  rw [e1, e2]
  simp only [Spec.keccakF, Fin.val_mk]

/-- An input word of node `m + n`, read through the relocation by `m` nodes. -/
theorem env_in (input : Int → BitVec 64) (S : State (BitVec 64)) (m n j : Nat) (hin : ∀ q, S.mem rInput q = input q) :
    envOf S ((rho m).var (memVar rInput (Int.ofNat (10 * n + j)))) = nodeWords input (m + n) j := by
  rw [rho_var_in, envOf_mem, hin]
  unfold nodeWords
  congr 1
  simp only [Int.ofNat_eq_coe]
  omega

/-- An output word of node `m + n`, read through the relocation by `m` nodes. -/
theorem env_out (S : State (BitVec 64)) (m n j : Nat) :
    envOf S ((rho m).var (memVar rOutput (Int.ofNat (5 * n + j)))) = S.mem rOutput (Int.ofNat (5 * (m + n) + j)) := by
  rw [rho_var_out, envOf_mem]
  congr 1
  simp only [Int.ofNat_eq_coe]
  omega

/-- The alignment test of the RVV kernels on node-aligned buffers: `(a0 | a1) & 7 = 0`. -/
theorem align_zero (o i : Nat) :
    (gprWord ⟨rOutput, 40 * (o : Int)⟩ ||| gprWord ⟨rInput, 80 * (i : Int)⟩) &&& 7#64 = 0#64 := by
  rw [BitVec.and_or_distrib_right, gprWord_low3, gprWord_low3]
  show BitVec.ofInt 64 (40 * (o : Int)) &&& 7#64 ||| BitVec.ofInt 64 (80 * (i : Int)) &&& 7#64 = 0#64
  have h1 : BitVec.ofInt 64 (40 * (o : Int)) = BitVec.ofNat 64 o * 40#64 := by
    rw [show 40 * (o : Int) = ((40 * o : Nat) : Int) by push_cast; rfl, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_comm]
  have h2 : BitVec.ofInt 64 (80 * (i : Int)) = BitVec.ofNat 64 i * 80#64 := by
    rw [show 80 * (i : Int) = ((80 * i : Nat) : Int) by push_cast; rfl, BitVec.ofInt_natCast]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_comm]
  rw [h1, h2]
  generalize BitVec.ofNat 64 o = x
  generalize BitVec.ofNat 64 i = y
  bv_decide

/-! ## The library layer under a vector-length choice (keccak320) -/

section
open Keccaktree.Asm.K320.LibX86 Keccaktree.Asm.K320.LibTable

/-- What a RISC-V kernel's all-count proof provides under the choice `ch`. -/
def NormThmRvCh (V : Nat) (ch : Nat → Nat) (rodata : Array (BitVec 64)) (prog : Array Riscv.Instr) (entry : Nat)
    (steps : Nat → Nat → Nat) (targets : List String) : Prop :=
  ∀ (off count : Nat) (input : Int → BitVec 64) (S : State (BitVec 64)),
    EntryR off count input S → 80 * (off + count) ≤ 2 ^ 54 → S.pc = entry →
    Keccaktree.Asm.K320.Library.Outcome EntryRv Digest targets off count input S ((Riscv.isaCh V ch).run rodata prog (steps off count) S)

/-- **A RISC-V kernel of the library under the vector-length choice `ch`** (any `vl` at entry). -/
def mkKernelRvCh (V : Nat) (ch : Nat → Nat) (name : String) (rank : Nat) (targets : List String)
    (rodata : Array (BitVec 64)) (prog : Array Riscv.Instr) (entry : Nat) (steps : Nat → Nat → Nat) (ann : Nat → Dom)
    (hann : Riscv.AnnOk prog ann) (hentry : ann entry = Dom.all)
    (h : NormThmRvCh V ch rodata prog entry steps targets) : Keccaktree.Asm.K320.Library.KernelThm (Riscv.isaCh V ch) EntryRv Digest where
  name := name
  rank := rank
  targets := targets
  rodata := rodata
  prog := prog
  entry := entry
  steps := steps
  thm := fun off count input S hS => by
    obtain ⟨hE, hb⟩ := hS
    have h0 := h off count input { normCtl S with pc := entry } (hE.with_pc entry) hb rfl
    obtain ⟨c', hc'⟩ := Riscv.run_ovr_ann_ch V ch rodata prog ann hann (steps off count) { normCtl S with pc := entry }
      (Ctl.of { S with pc := entry }) h0.2.1
    have hS1 : ovr (ann ({ normCtl S with pc := entry } : State (BitVec 64)).pc) (Ctl.of { S with pc := entry })
        { normCtl S with pc := entry } = { S with pc := entry } := by
      show ovr (ann entry) _ (normCtl { S with pc := entry }) = _
      rw [hentry, ovr_normCtl]
    rw [hS1] at hc'
    rw [hc']
    exact Keccaktree.Asm.K320.LibRv.outcome_ovr_rv targets off count input _ _ _ _ _ rfl h0

/-- **The RISC-V library under any vector-length choice.** -/
theorem lib_rv_ch (V : Nat) (ch : Nat → Nat) (T : Keccaktree.Asm.K320.Library.Table (Riscv.isaCh V ch) EntryRv Digest)
    (hT : T.shape = rvShape) :
    ∀ K ∈ T, ∀ (off count : Nat) (input : Int → BitVec 64) (S : State (BitVec 64)),
      EntryRv K.name off count input S → Keccaktree.Asm.K320.Library.LibOk T K off count input S :=
  lib_of_shape T rvShape hT rvShape_ok

end

end Keccaktree.Kernels.K320.RvvBase
