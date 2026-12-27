import Keccaktree.Asm.X86Run
import Keccaktree.Asm.LibX86
import Keccaktree.Kernels.Avx2Hybrid.Program
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
/-!
# `keccaktree_keccak256_avx2_hybrid`: the per-core dispatcher

The stub reads the logical CPU number (`rdpid`), looks its core type up in a 256-byte table (`.bss`),
and on the first call per CPU asks `cpuid` leaf 1AH and records the answer; then it tail-calls
avx2_x8 or avx2_x6 with the arguments untouched.

`kernel`: from `EntryX86` of the stub, **for any count, any table contents and any `rdpid` / `cpuid`
results** (the oracle and the table are memory words that `Entry` leaves arbitrary), 30 steps of the
fetch-execute loop halt without a model fault in a tail call to avx2_x8 or avx2_x6 from that
kernel's `EntryX86` with the same node offset, count and input; the input and the output region are
not written (`Keep`).

The table index is a data value, so the stub is not run by the symbolic executor: the proof follows
the 30 instructions on a concrete state (`Asm/X86Run.lean`), branching on the flags only.
-/
namespace Keccaktree.Kernels.Avx2Hybrid
open Keccaktree.Asm Keccaktree.Asm.X86 Keccaktree.Asm.LibX86

abbrev x8 : String := "keccaktree_keccak256_avx2_x8"
abbrev x6 : String := "keccaktree_keccak256_avx2_x6"

local notation "run" => X86.isa.run rodata prog

/-- What every step of the stub keeps of the entry state `S`: no fault, the call depth, the pointer
view, `rsi` / `rdi`, and every word of the input and the output region. -/
structure Keep (S T : State (BitVec 64)) : Prop where
  err : T.err = false
  depth : T.depth = S.depth
  g : T.g = Vector.replicate 32 ⟨0, 0⟩
  rsi : T.getGD 6 = S.getGD 6
  rdi : T.getGD 7 = S.getGD 7
  inp : ∀ q, T.mem rInput q = S.mem rInput q
  out : ∀ q, T.mem rOutput q = S.mem rOutput q

/-- Within `N` steps from `T` the stub halts in a tail call to one of the two kernels, with `rdx = c0`,
the stack pointer back at the top, and `Keep`. -/
def Done (S T : State (BitVec 64)) (c0 : BitVec 64) (N : Nat) : Prop :=
  ∃ n, n ≤ N ∧ ∃ name, name ∈ [x8, x6] ∧ (run n T).halted = true ∧ (run n T).tail = some name ∧ Keep S (run n T) ∧
    (run n T).getGD 2 = c0 ∧ (run n T).getGD 4 = gprWord ⟨rStack, 1048576⟩

theorem Done.step {S T : State (BitVec 64)} {c0 : BitVec 64} {N : Nat} (a : Nat) (h : Done S (run a T) c0 N) :
    Done S T c0 (a + N) := by
  obtain ⟨n, hn, name, hm, h1, h2, h3, h4, h5⟩ := h
  refine ⟨a + n, by omega, name, hm, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Isa.run_add] <;> assumption

theorem Done.mono {S T : State (BitVec 64)} {c0 : BitVec 64} {N M : Nat} (h : Done S T c0 N) (hN : N ≤ M) : Done S T c0 M := by
  obtain ⟨n, hn, rest⟩ := h
  exact ⟨n, Nat.le_trans hn hN, rest⟩

theorem memStore_same (m : Region → Int → BitVec 64) (r : Region) (q : Int) (v : BitVec 64) : memStore m r q v r q = v := by
  simp [memStore]

theorem memStore_ne (m : Region → Int → BitVec 64) (r : Region) (q : Int) (v : BitVec 64) (r' : Region) (q' : Int)
    (h : r' ≠ r) : memStore m r q v r' q' = m r' q' := by
  simp [memStore, h]
theorem ms_in_st (m : Region → Int → BitVec 64) (q : Int) (v : BitVec 64) (q' : Int) :
    memStore m rStack q v rInput q' = m rInput q' := memStore_ne _ _ _ _ _ _ (by decide)
theorem ms_out_st (m : Region → Int → BitVec 64) (q : Int) (v : BitVec 64) (q' : Int) :
    memStore m rStack q v rOutput q' = m rOutput q' := memStore_ne _ _ _ _ _ _ (by decide)
theorem ms_in_dt (m : Region → Int → BitVec 64) (q : Int) (v : BitVec 64) (q' : Int) :
    memStore m rData q v rInput q' = m rInput q' := memStore_ne _ _ _ _ _ _ (by decide)
theorem ms_out_dt (m : Region → Int → BitVec 64) (q : Int) (v : BitVec 64) (q' : Int) :
    memStore m rData q v rOutput q' = m rOutput q' := memStore_ne _ _ _ _ _ _ (by decide)
theorem ms_st_dt (m : Region → Int → BitVec 64) (q : Int) (v : BitVec 64) (q' : Int) :
    memStore m rData q v rStack q' = m rStack q' := memStore_ne _ _ _ _ _ _ (by decide)

macro "wf" : tactic => `(tactic| (simp only [Addr.wf]; omega))
macro "al" : tactic => `(tactic| first | rfl | (simp only []; omega) | decide)

set_option hygiene false in
/-- `Keep` of an updated state, from `Keep` of `T` (its fields `he … hout` in scope). -/
macro "keep" : tactic => `(tactic|
  exact ⟨by pj [he], by pj [hd], by pj [hg], by pj [hsi], by pj [hdi],
    fun q => by pj [hin, ms_in_st, ms_in_dt], fun q => by pj [hout, ms_out_st, ms_out_dt]⟩)

/-! ## The last instructions: restore `rdx`, `rcx`, `rbx`, select the kernel (24 … 29) -/


theorem p6 (S T : State (BitVec 64)) (c0 r : BitVec 64) (hK : Keep S T) (hh : T.halted = false) (hpc : T.pc = 24)
    (hsp : T.getGD 4 = gprWord ⟨rStack, 1048552⟩) (hcell : T.mem rStack 131069 = c0)
    (h10 : T.getGD 10 = r) (hr : r >>> 56 = 0#64) : Done S T c0 6 := by
  obtain ⟨he, hd, hg, hsi, hdi, hin, hout⟩ := hK
  have e1 : run 4 T = _ := step_eq rodata prog 3 4 T _ (.pop 2) rfl hh (by pi [hpc])
    (exec_pop_bv rodata T hh 2 ⟨rStack, 1048552⟩ hsp (by wf) (by al) (by decide))
  have e2 := e1.trans (step_eq rodata prog 2 3 _ _ (.pop 1) rfl (by pj [hh]) (by pi [hpc])
    (exec_pop_bv rodata _ (by pj [hh]) 1 ⟨rStack, 1048560⟩ (by pj []) (by wf) (by al) (by decide)))
  have e3 := e2.trans (step_eq rodata prog 1 2 _ _ (.pop 3) rfl (by pj [hh]) (by pi [hpc])
    (exec_pop_bv rodata _ (by pj [hh]) 3 ⟨rStack, 1048568⟩ (by pj []) (by wf) (by al) (by decide)))
  have e4 := e3.trans (step_eq rodata prog 0 1 _ _ (.cmpi 10 1) rfl (by pj [hh]) (by pi [hpc])
    (exec_cmpi_bv rodata _ (by pj [hh]) 10 1 r (by pj [h10]) hr))
  rw [pj_run_zero] at e4
  generalize hz : decide ((r.toNat : Int) = 1) = z at e4
  generalize decide ((r.toNat : Int) < 1) = c at e4
  cases z
  · -- not equal: `jmp avx2_x6`
    have f0 := congrArg (X86.isa.run rodata prog 2) e4
    have f1 := f0.trans (step_eq rodata prog 1 2 _ _ (.jcct .e x8) rfl (by pj [hh]) (by pi [hpc])
      (exec_jcct_not rodata _ (by pj [hh]) .e x8 (by simp only [condHolds, pj_next_zf, pj_setZC_zf])))
    have f2 := f1.trans (step_eq rodata prog 0 1 _ _ (.tailcall x6) rfl (by pj [hh]) (by pi [hpc])
      (exec_tailcall_bv rodata _ (by pj [hh]) x6))
    rw [pj_run_zero] at f2
    have f3 : run (4 + 2) T = _ := (Isa.run_add X86.isa rodata prog 4 2 T).trans f2
    refine ⟨4 + 2, by decide, x6, by simp, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [f3]
    · pj []
    · pj []
    · keep
    · pj [hcell]
    · pj []
  · -- equal: `je avx2_x8`
    have f0 := congrArg (X86.isa.run rodata prog 1) e4
    have f1 := f0.trans (step_eq rodata prog 0 1 _ _ (.jcct .e x8) rfl (by pj [hh]) (by pi [hpc])
      (exec_jcct_taken rodata _ (by pj [hh]) .e x8 (by simp only [condHolds, pj_next_zf, pj_setZC_zf])))
    rw [pj_run_zero] at f1
    have f3 : run (4 + 1) T = _ := (Isa.run_add X86.isa rodata prog 4 1 T).trans f1
    refine ⟨4 + 1, by decide, x8, by simp, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [f3]
    · pj []
    · pj []
    · keep
    · pj [hcell]
    · pj []

/-! ## `jne` over the table update (22, 23) -/

theorem p5b (S T : State (BitVec 64)) (c0 r xv : BitVec 64) (hK : Keep S T) (hh : T.halted = false) (hpc : T.pc = 22)
    (hsp : T.getGD 4 = gprWord ⟨rStack, 1048552⟩) (hcell : T.mem rStack 131069 = c0)
    (h10 : T.getGD 10 = r) (hr : r >>> 56 = 0#64) (h9 : T.getGD 9 = gprWord ⟨rData, 0⟩)
    (h11 : T.getGD 11 = xv) (hxv : xv >>> 56 = 0#64) : Done S T c0 8 := by
  obtain ⟨he, hd, hg, hsi, hdi, hin, hout⟩ := hK
  cases hz : T.zf
  · -- the thread moved between the two `rdpid`: do not record
    have e1 : run 1 T = _ := step_eq rodata prog 0 1 T _ (.jcc .ne 24) rfl hh (by pi [hpc])
      (exec_jcc_taken rodata T hh .ne 24 (by simp only [condHolds, hz, Bool.not_false]))
    rw [pj_run_zero] at e1
    refine Done.mono (Done.step 1 (p6 S _ c0 r ?_ ?_ ?_ ?_ ?_ ?_ hr)) (by decide) <;> rw [e1]
    · keep
    · pj [hh]
    · pj []
    · pj [hsp]
    · pj [hcell]
    · pj [h10]
  · have e1 : run 2 T = _ := step_eq rodata prog 1 2 T _ (.jcc .ne 24) rfl hh (by pi [hpc])
      (exec_jcc_not rodata T hh .ne 24 (by simp only [condHolds, hz, Bool.not_true]))
    have e2 := e1.trans (step_eq rodata prog 0 1 _ _ (.storeb 9 11 10) rfl (by pj [hh]) (by pi [hpc])
      (exec_storeb_bv rodata _ (by pj [hh]) 9 11 10 ⟨rData, 0⟩ xv (by pj [h9]) (by wf) (by pj [h11]) hxv (by decide)))
    rw [pj_run_zero] at e2
    refine Done.mono (Done.step 2 (p6 S _ c0 r ?_ ?_ ?_ ?_ ?_ ?_ hr)) (by decide) <;> rw [e2]
    · keep
    · pj [hh]
    · pi [hpc]
    · pj [hsp]
    · pj [hcell, ms_st_dt]
    · pj [h10]

/-! ## The second `rdpid` and the comparison with the first (19 … 21) -/

theorem p5a (S T : State (BitVec 64)) (c0 r xv : BitVec 64) (hK : Keep S T) (hh : T.halted = false) (hpc : T.pc = 19)
    (hsp : T.getGD 4 = gprWord ⟨rStack, 1048552⟩) (hcell : T.mem rStack 131069 = c0)
    (h10 : T.getGD 10 = r) (hr : r >>> 56 = 0#64) (h9 : T.getGD 9 = gprWord ⟨rData, 0⟩)
    (h11 : T.getGD 11 = xv) (hxv : xv >>> 56 = 0#64) : Done S T c0 11 := by
  obtain ⟨he, hd, hg, hsi, hdi, hin, hout⟩ := hK
  have e1 : run 3 T = _ := step_eq rodata prog 2 3 T _ (.rdpid 0) rfl hh (by pi [hpc]) (exec_rdpid_bv rodata T hh 0)
  have e2 := e1.trans (step_eq rodata prog 1 2 _ _ (.movzxb 0 0) rfl (by pj [hh]) (by pi [hpc])
    (exec_movzxb_bv rodata _ (by pj [hh]) 0 0))
  have e3 := e2.trans (step_eq rodata prog 0 1 _ _ (.cmpr 0 11) rfl (by pj [hh]) (by pi [hpc])
    (exec_cmpr_bv rodata _ (by pj [hh]) 0 11 _ xv rfl (by pj []; exact and_ff_num _) (by pj [h11]) hxv))
  rw [pj_run_zero] at e3
  refine Done.mono (Done.step 3 (p5b S _ c0 r xv ?_ ?_ ?_ ?_ ?_ ?_ hr ?_ ?_ hxv)) (by decide) <;> rw [e3]
  · keep
  · pj [hh]
  · pi [hpc]
  · pj [hsp]
  · pj [hcell]
  · pj [h10]
  · pj [h9]
  · pj [h11]

/-! ## The core type from `cpuid` leaf 1AH (14 … 18) -/

theorem p4 (S T : State (BitVec 64)) (c0 xv : BitVec 64) (hK : Keep S T) (hh : T.halted = false) (hpc : T.pc = 14)
    (hsp : T.getGD 4 = gprWord ⟨rStack, 1048552⟩) (hcell : T.mem rStack 131069 = c0)
    (h9 : T.getGD 9 = gprWord ⟨rData, 0⟩) (h11 : T.getGD 11 = xv) (hxv : xv >>> 56 = 0#64) : Done S T c0 16 := by
  obtain ⟨he, hd, hg, hsi, hdi, hin, hout⟩ := hK
  have e1 : run 5 T = _ := step_eq rodata prog 4 5 T _ (.shr32 0 24) rfl hh (by pi [hpc]) (exec_shr32_bv rodata T hh 0 24)
  have e2 := e1.trans (step_eq rodata prog 3 4 _ _ (.xorz 10) rfl (by pj [hh]) (by pi [hpc])
    (exec_xorz_bv rodata _ (by pj [hh]) 10))
  have e3 := e2.trans (step_eq rodata prog 2 3 _ _ (.cmpi 0 32) rfl (by pj [hh]) (by pi [hpc])
    (exec_cmpi_bv rodata _ (by pj [hh]) 0 32 _ rfl (by pj []; bv_decide)))
  have e4 := e3.trans (step_eq rodata prog 1 2 _ _ (.setcc .e 10) rfl (by pj [hh]) (by pi [hpc])
    (exec_setcc_bv rodata _ (by pj [hh]) .e 10))
  have e5 := e4.trans (step_eq rodata prog 0 1 _ _ (.inc32 10) rfl (by pj [hh]) (by pi [hpc])
    (exec_inc32_bv rodata _ (by pj [hh]) 10))
  rw [pj_run_zero] at e5
  refine Done.mono (Done.step 5 (p5a S _ c0 _ xv ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_ hxv)) (by decide) <;> rw [e5]
  · keep
  · pj [hh]
  · pi [hpc]
  · pj [hsp]
  · pj [hcell]
  · pj []; exact and_lo32_num _
  · pj [h9]
  · pj [h11]

/-! ## The first call on this CPU: save `rbx`, `rcx`, `rdx`, ask `cpuid` (7 … 13) -/

theorem p3 (S T : State (BitVec 64)) (x : BitVec 64) (hK : Keep S T) (hh : T.halted = false) (hpc : T.pc = 7)
    (hsp : T.getGD 4 = gprWord ⟨rStack, 1048576⟩) (h9 : T.getGD 9 = gprWord ⟨rData, 0⟩) :
    Done S T (T.getGD 2) 23 := by
  obtain ⟨he, hd, hg, hsi, hdi, hin, hout⟩ := hK
  have e1 : run 7 T = _ := step_eq rodata prog 6 7 T _ (.push 3) rfl hh (by pi [hpc])
    (exec_push_bv rodata T hh 3 ⟨rStack, 1048576⟩ hsp (by wf) (by al) (by decide))
  have e2 := e1.trans (step_eq rodata prog 5 6 _ _ (.push 1) rfl (by pj [hh]) (by pi [hpc])
    (exec_push_bv rodata _ (by pj [hh]) 1 ⟨rStack, 1048568⟩ (by pj []) (by wf) (by al) (by decide)))
  have e3 := e2.trans (step_eq rodata prog 4 5 _ _ (.push 2) rfl (by pj [hh]) (by pi [hpc])
    (exec_push_bv rodata _ (by pj [hh]) 2 ⟨rStack, 1048560⟩ (by pj []) (by wf) (by al) (by decide)))
  have e4 := e3.trans (step_eq rodata prog 3 4 _ _ (.mov32 11 0) rfl (by pj [hh]) (by pi [hpc])
    (exec_mov32_bv rodata _ (by pj [hh]) 11 0))
  have e5 := e4.trans (step_eq rodata prog 2 3 _ _ (.movi 0 26) rfl (by pj [hh]) (by pi [hpc])
    (exec_movi_bv rodata _ (by pj [hh]) 0 26))
  have e6 := e5.trans (step_eq rodata prog 1 2 _ _ (.xorz 1) rfl (by pj [hh]) (by pi [hpc])
    (exec_xorz_bv rodata _ (by pj [hh]) 1))
  have e7 := e6.trans (step_eq rodata prog 0 1 _ _ .cpuid rfl (by pj [hh]) (by pi [hpc])
    (exec_cpuid_bv rodata _ (by pj [hh])))
  rw [pj_run_zero] at e7
  refine Done.mono (Done.step 7 (p4 S _ (T.getGD 2) _ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_)) (by decide) <;> rw [e7]
  · keep
  · pj [hh]
  · pi [hpc]
  · pj []
  · pj [memStore_same]
  · pj [h9]
  · pj []; exact and_lo32_num _

/-! ## The table lookup decides, or the slow path starts (4 … 6) -/

theorem p2b (S T : State (BitVec 64)) (c0 : BitVec 64) (hK : Keep S T) (hh : T.halted = false) (hpc : T.pc = 5)
    (h2 : T.getGD 2 = c0) (hsp : T.getGD 4 = gprWord ⟨rStack, 1048576⟩) (h9 : T.getGD 9 = gprWord ⟨rData, 0⟩) :
    Done S T c0 25 := by
  obtain ⟨he, hd, hg, hsi, hdi, hin, hout⟩ := hK
  cases hz : T.zf
  · have e1 : run 2 T = _ := step_eq rodata prog 1 2 T _ (.jcct .e x8) rfl hh (by pi [hpc])
      (exec_jcct_not rodata T hh .e x8 (by simp only [condHolds, hz]))
    cases hc : T.cf
    · -- above 1: an E-core
      have e2 := e1.trans (step_eq rodata prog 0 1 _ _ (.jcct .a x6) rfl (by pj [hh]) (by pi [hpc])
        (exec_jcct_taken rodata _ (by pj [hh]) .a x6
          (by simp only [condHolds, pj_next_zf, pj_next_cf, hz, hc, Bool.not_false, Bool.and_self])))
      rw [pj_run_zero] at e2
      refine ⟨2, by decide, x6, by simp, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [e2]
      · pj []
      · pj []
      · keep
      · pj [h2]
      · pj [hsp]
    · -- 0: not seen yet
      have e2 := e1.trans (step_eq rodata prog 0 1 _ _ (.jcct .a x6) rfl (by pj [hh]) (by pi [hpc])
        (exec_jcct_not rodata _ (by pj [hh]) .a x6
          (by simp only [condHolds, pj_next_zf, pj_next_cf, hz, hc, Bool.not_false, Bool.not_true, Bool.false_and])))
      rw [pj_run_zero] at e2
      have h := p3 S (run 2 T) 0#64 (by rw [e2]; keep) (by rw [e2]; pj [hh]) (by rw [e2]; pi [hpc]) (by rw [e2]; pj [hsp])
        (by rw [e2]; pj [h9])
      have h2' : (run 2 T).getGD 2 = c0 := by rw [e2]; pj [h2]
      rw [h2'] at h
      exact Done.mono (Done.step 2 h) (by decide)
  · -- 1: a P-core
    have e1 : run 1 T = _ := step_eq rodata prog 0 1 T _ (.jcct .e x8) rfl hh (by pi [hpc])
      (exec_jcct_taken rodata T hh .e x8 (by simp only [condHolds, hz]))
    rw [pj_run_zero] at e1
    refine ⟨1, by decide, x8, by simp, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [e1]
    · pj []
    · pj []
    · keep
    · pj [h2]
    · pj [hsp]

/-! ## `rdpid`, the table byte, the compare (0 … 4) -/

theorem p1 (S T : State (BitVec 64)) (c0 : BitVec 64) (hK : Keep S T) (hh : T.halted = false) (hpc : T.pc = 0)
    (h2 : T.getGD 2 = c0) (hsp : T.getGD 4 = gprWord ⟨rStack, 1048576⟩) : Done S T c0 30 := by
  obtain ⟨he, hd, hg, hsi, hdi, hin, hout⟩ := hK
  have e1 : run 5 T = _ := step_eq rodata prog 4 5 T _ (.rdpid 0) rfl hh (by pi [hpc]) (exec_rdpid_bv rodata T hh 0)
  have e2 := e1.trans (step_eq rodata prog 3 4 _ _ (.movzxb 0 0) rfl (by pj [hh]) (by pi [hpc])
    (exec_movzxb_bv rodata _ (by pj [hh]) 0 0))
  have e3 := e2.trans (step_eq rodata prog 2 3 _ _ (.leaw 9 0) rfl (by pj [hh]) (by pi [hpc])
    (exec_leaw_bv rodata _ (by pj [hh]) 9 0))
  have e4 := e3.trans (step_eq rodata prog 1 2 _ _ (.loadb 10 9 0) rfl (by pj [hh]) (by pi [hpc])
    (exec_loadb_bv rodata _ (by pj [hh]) 10 9 0 ⟨rData, 0⟩ _ (by pj []; rfl) (by wf) rfl (by pj []; exact and_ff_num _) (by decide)))
  have e5 := e4.trans (step_eq rodata prog 0 1 _ _ (.cmpi 10 1) rfl (by pj [hh]) (by pi [hpc])
    (exec_cmpi_bv rodata _ (by pj [hh]) 10 1 _ rfl (by pj []; exact and_ff_num _)))
  rw [pj_run_zero] at e5
  refine Done.mono (Done.step 5 (p2b S _ c0 ?_ ?_ ?_ ?_ ?_ ?_)) (by decide) <;> rw [e5]
  · keep
  · pj [hh]
  · pi [hpc]
  · pj [h2]
  · pj [hsp]
  · pj []; rfl

/-! ## The library theorem of the stub -/

theorem entry_eq : entry = 0 := rfl

/-- **`keccaktree_keccak256_avx2_hybrid`**: for any count, table contents and `rdpid` / `cpuid` results, the stub halts
without a model fault in a tail call to avx2_x8 or avx2_x6 from that kernel's entry state (same node offset, count and
input), having written neither the input nor the output region. -/
def kernel : Library.KernelThm X86.isa EntryX86 Digest where
  name := "keccaktree_keccak256_avx2_hybrid"
  rank := 5
  targets := [x8, x6]
  rodata := rodata
  prog := prog
  entry := entry
  steps := fun _ _ => 30
  thm := fun off count input S hS => by
    obtain ⟨hE, hb⟩ := hS
    have hK : Keep S { S with pc := entry } :=
      ⟨hE.ok.1, rfl, hE.ctrl.1, rfl, rfl, fun _ => rfl, fun _ => rfl⟩
    obtain ⟨n, hn, name, hm, h1, h2, h3, h4, h5⟩ :=
      p1 S { S with pc := entry } (S.getGD 2) hK hE.ok.2.1 rfl rfl hE.rsp
    rw [run_more rodata prog n 30 _ hn h1]
    refine ⟨h1, h3.err, fun q _ => h3.out q, Or.inr ⟨name, 0, h2, hm, Nat.zero_le _, fun n hn => absurd hn (Nat.not_lt_zero n), ?_⟩⟩
    refine ⟨⟨⟨h3.g, normCtl_k _, rfl, rfl, rfl, rfl, rfl, ?_⟩, ⟨h3.err, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩, by simpa using hb⟩
    · exact h3.depth.trans hE.ctrl.2.2.2.2.2.2.2
    · exact h4.trans hE.rdx
    · exact h5
    · exact h3.rsi.trans hE.rsi
    · exact h3.rdi.trans hE.rdi
    · intro q; exact (h3.inp q).trans (hE.inp q)

end Keccaktree.Kernels.Avx2Hybrid
