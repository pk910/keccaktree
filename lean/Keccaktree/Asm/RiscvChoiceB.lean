import Keccaktree.Asm.RiscvChoice
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
/-!
# RISC-V with any legal vector-length choice, also at `e8` (byte copies of any length)

`Riscv.exec` (and `isaCh`) set `vl = min(avl, VLMAX)` at `vsetvli … e8, m<k>` and move whole words in
`vle8` / `vse8`.  RVV 1.0 §6.3 allows any `⌈avl/2⌉ ≤ vl ≤ VLMAX` when `VLMAX < avl < 2·VLMAX`, and such a
`vl` need not be a multiple of 8.  The keccak320 RVV kernels ask for `80·vl` bytes at `e8, m8`
(`VLMAX = 64·vlmax` bytes) in the copy of a misaligned input, inside that window.

`isaChB V ch ch8` is the instruction set without that assumption:
* `vsetvli … e64` takes `vl = ch avl` (as `isaCh`), `LegalVl V ch`;
* `vsetvli … e8, m<k>` takes `vl = ch8 k avl` bytes, `LegalVl (8·V·k) (ch8 k)` (`LegalVl8`);
* `vle8` / `vse8` move `vl` bytes for **any** `vl`: `vl / 8` whole words as in `Riscv.exec`, and for
  `r = vl % 8 ≠ 0` the low `r` bytes of one more word (`mergeLow`).  A load keeps the other bytes of
  that register word (tail undisturbed, as `Riscv.setActive` does for lanes: one of the behaviours
  `ta` allows); a store keeps the other bytes of that memory word (the hardware does not write them);
* every other instruction is `Riscv.exec V`.

For `vl % 8 = 0` the byte moves are those of `Riscv.exec` (`execChB_vle8_words`, `execChB_vse8_words`),
and with the `min` choices the whole instruction set is `isa V` on such states.  The partial load reads
the whole last word (up to 7 bytes beyond the `vl` bytes; the model's loads have no bounds).
-/
namespace Keccaktree.Asm.Riscv
open Keccaktree.Asm
open Keccaktree.Asm.X86 hiding gx setX withX next getGD_map setGD_map setGD_map' gx_map_some setX_map next_map condHolds_map
open Keccaktree.Asm.Arm (gx setX withX addr withAddr addr_map_some)
open LaneOps

variable {α : Type} [LaneOps α]

/-- The legal choices at `vsetvli … e8, m<k>`: RVV 1.0 §6.3 for `VLMAX = 8·V·k` bytes, for every `k`. -/
def LegalVl8 (V : Nat) (ch8 : Nat → Nat → Nat) : Prop := ∀ k, LegalVl (8 * V * k) (ch8 k)

/-- The choice of the deterministic model. -/
theorem legal8_min (V : Nat) : LegalVl8 V (fun k a => min a (8 * V * k)) := fun k => legal_min (8 * V * k)

/-- The low `r` bytes of a word (`r < 8`). -/
def loMask (r : Nat) : BitVec 64 := BitVec.allOnes 64 >>> (64 - 8 * r)

/-- The low `r` bytes of `x`, the other bytes of `w`. -/
def mergeLow (w x : α) (r : Nat) : α := or (and w (const (~~~ loMask r))) (and x (const (loMask r)))

/-- `n` whole words `ws 0 .. ws (n-1)` and a last word: the low `r` bytes of `ws n`, the rest of `keep`. -/
def partWords (n r : Nat) (keep : α) (ws : Nat → α) : List α :=
  (List.range (n + 1)).map fun j => if j < n then ws j else mergeLow keep (ws n) r

@[simp] theorem partWords_length (n r : Nat) (keep : α) (ws : Nat → α) : (partWords n r keep ws).length = n + 1 := by
  simp [partWords]

def Instr.isE8 : Instr → Bool
  | .vsetvlie8 _ _ _ | .vle8 _ _ | .vse8 _ _ => true
  | _ => false

def execChB (V : Nat) (ch : Nat → Nat) (ch8 : Nat → Nat → Nat) (rodata : Array (BitVec 64)) (i : Instr) (s : State α) :
    State α :=
  if s.halted then s else
  match i with
  | .vsetvlie8 d a lmul =>
    match asConst (getR s a) with
    | some avl => next { setR s d (const (BitVec.ofNat 64 (ch8 lmul avl.toNat))) with vl := ch8 lmul avl.toNat }
    | none => s.fail
  | .vle8 d base =>
    if s.vl % 8 = 0 then exec V rodata (.vle8 d base) s else
    withAddr s base 0 fun a =>
      if 0 < V then
        match loadBytes rodata s a (s.vl / 8 + 1) with
        | some ws => next (setGroup V s d
            (partWords (s.vl / 8) (s.vl % 8) (groupWord V s d (s.vl / 8)) (fun j => ws.getD j (const 0))) (s.vl / 8 + 1))
        | none => s.fail
      else s.fail
  | .vse8 src base =>
    if s.vl % 8 = 0 then exec V rodata (.vse8 src base) s else
    withAddr s base 0 fun a =>
      if 0 < V then
        match loadBytes rodata s ⟨a.region, a.off + 8 * ((s.vl / 8 : Nat) : Int)⟩ 1 with
        | some [m] =>
          match storeBytes rodata s a (partWords (s.vl / 8) (s.vl % 8) m (fun j => groupWord V s src j)) (s.vl / 8 + 1) with
          | some s' => next s'
          | none => s.fail
        | _ => s.fail
      else s.fail
  | i => execCh V ch rodata i s

/-- Off the three `e8` instructions `isaChB` is `isaCh`. -/
theorem execChB_not_e8 (V : Nat) (ch : Nat → Nat) (ch8 : Nat → Nat → Nat) (rodata : Array (BitVec 64)) (i : Instr)
    (s : State α) (h : i.isE8 = false) : execChB V ch ch8 rodata i s = execCh V ch rodata i s := by
  cases hh : s.halted
  · cases i <;> simp [Instr.isE8] at h <;> simp only [execChB, hh, Bool.false_eq_true, ↓reduceIte]
  · rw [execCh_halted V ch rodata i s hh]; simp only [execChB, hh, ↓reduceIte]

/-- A byte load of whole words is the one of `Riscv.exec`. -/
theorem execChB_vle8_words (V : Nat) (ch : Nat → Nat) (ch8 : Nat → Nat → Nat) (rodata : Array (BitVec 64)) (d base : Nat)
    (s : State α) (h : s.vl % 8 = 0) : execChB V ch ch8 rodata (.vle8 d base) s = exec V rodata (.vle8 d base) s := by
  cases hh : s.halted
  · simp only [execChB, hh, Bool.false_eq_true, ↓reduceIte, h]
  · simp [execChB, exec, hh]

/-- A byte store of whole words is the one of `Riscv.exec`. -/
theorem execChB_vse8_words (V : Nat) (ch : Nat → Nat) (ch8 : Nat → Nat → Nat) (rodata : Array (BitVec 64)) (src base : Nat)
    (s : State α) (h : s.vl % 8 = 0) : execChB V ch ch8 rodata (.vse8 src base) s = exec V rodata (.vse8 src base) s := by
  cases hh : s.halted
  · simp only [execChB, hh, Bool.false_eq_true, ↓reduceIte, h]
  · simp [execChB, exec, hh]

/-- With the `min` choice the `e8` `vsetvli` is the one of `Riscv.exec`. -/
theorem execChB_vsetvlie8_min (V : Nat) (ch : Nat → Nat) (rodata : Array (BitVec 64)) (d a lmul : Nat) (s : State α) :
    execChB V ch (fun k x => min x (8 * V * k)) rodata (.vsetvlie8 d a lmul) s = exec V rodata (.vsetvlie8 d a lmul) s := by
  cases hh : s.halted
  · simp only [execChB, exec, hh, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp [execChB, exec, hh]

theorem execChB_halted (V : Nat) (ch : Nat → Nat) (ch8 : Nat → Nat → Nat) (rodata : Array (BitVec 64)) (i : Instr)
    (s : State α) (hh : s.halted = true) : execChB V ch ch8 rodata i s = s := by
  simp only [execChB, hh, ↓reduceIte]

section hom
variable {β : Type} [LaneOps β] {f : α → β}

theorem mergeLow_map (hl : IsLaneHom f) (w x : α) (r : Nat) : f (mergeLow w x r) = mergeLow (f w) (f x) r := by
  simp only [mergeLow, hl.or, hl.and, hl.const]

theorem partWords_map (hl : IsLaneHom f) (n r : Nat) (keep : α) (ws : Nat → α) :
    (partWords n r keep ws).map f = partWords n r (f keep) (fun j => f (ws j)) := by
  simp only [partWords, List.map_map]
  apply List.map_congr_left; intro j _
  simp only [Function.comp_apply]
  by_cases hc : j < n
  · simp only [hc, ↓reduceIte]
  · simp only [hc, ↓reduceIte]; exact mergeLow_map hl _ _ _

theorem execChB_map (hf : IsHom f) (V : Nat) (ch : Nat → Nat) (ch8 : Nat → Nat → Nat) (rodata : Array (BitVec 64))
    (i : Instr) (st : State α) (hne : (execChB V ch ch8 rodata i st).err = false) :
    execChB V ch ch8 rodata i (mapState f st) = mapState f (execChB V ch ch8 rodata i st) := by
  cases hh : st.halted
  · cases he : i.isE8
    · rw [execChB_not_e8 V ch ch8 rodata i _ he, execChB_not_e8 V ch ch8 rodata i _ he]
      rw [execChB_not_e8 V ch ch8 rodata i _ he] at hne
      exact execCh_map hf V ch rodata i st hne
    · cases i <;> simp [Instr.isE8] at he
      case vsetvlie8 d a lmul =>
        simp only [execChB, hh, halted_map, Bool.false_eq_true, ↓reduceIte, getR_map hf] at hne ⊢
        rcases hx : LaneOps.asConst (getR st a) with _ | x
        · simp only [hx, fail_err'] at hne; exact absurd hne (by decide)
        · simp only [hf.asConst _ _ hx]
          rw [setR_map' _ _ _ _ (hf.const _)]; rfl
      case vle8 d base =>
        by_cases h8 : st.vl % 8 = 0
        · rw [execChB_vle8_words V ch ch8 rodata d base _ (by simpa using h8), execChB_vle8_words V ch ch8 rodata d base _ h8]
          rw [execChB_vle8_words V ch ch8 rodata d base _ h8] at hne
          exact exec_map hf V rodata _ st hne
        · simp only [execChB, hh, halted_map, Bool.false_eq_true, ↓reduceIte, vl_map, h8, withAddr] at hne ⊢
          rcases ha : addr st base 0 with _ | a
          · simp only [ha, fail_err'] at hne; exact absurd hne (by decide)
          · simp only [addr_map_some hf _ _ _ _ ha, loadBytes_map hf, groupWord_map hf]
            split
            · rcases (loadBytes rodata st a (st.vl / 8 + 1)) with _ | ws
              · rfl
              · simp only [Option.map_some, X86.getD_map hf.lane]
                rw [← next_map, ← partWords_map hf.lane, setGroup_map hf]
            · rfl
      case vse8 src base =>
        by_cases h8 : st.vl % 8 = 0
        · rw [execChB_vse8_words V ch ch8 rodata src base _ (by simpa using h8), execChB_vse8_words V ch ch8 rodata src base _ h8]
          rw [execChB_vse8_words V ch ch8 rodata src base _ h8] at hne
          exact exec_map hf V rodata _ st hne
        · simp only [execChB, hh, halted_map, Bool.false_eq_true, ↓reduceIte, vl_map, h8, withAddr] at hne ⊢
          rcases ha : addr st base 0 with _ | a
          · simp only [ha, fail_err'] at hne; exact absurd hne (by decide)
          · simp only [addr_map_some hf _ _ _ _ ha, loadBytes_map hf, groupWord_map hf]
            split
            · rcases (loadBytes rodata st ⟨a.region, a.off + 8 * ((st.vl / 8 : Nat) : Int)⟩ 1) with _ | l
              · rfl
              · rcases l with _ | ⟨m, _ | ⟨m2, l⟩⟩
                · rfl
                · simp only [Option.map_some, List.map_cons, List.map_nil]
                  rw [← partWords_map hf.lane, storeBytes_map hf]
                  rcases (storeBytes rodata st a (partWords (st.vl / 8) (st.vl % 8) m (fun j => groupWord V st src j))
                    (st.vl / 8 + 1)) with _ | s'
                  · rfl
                  · simp only [Option.map_some, next_map]
                · rfl
            · rfl
  · rw [execChB_halted V ch ch8 rodata i _ (by rw [halted_map]; exact hh), execChB_halted V ch ch8 rodata i _ hh]

end hom

theorem err_execChB (V : Nat) (ch : Nat → Nat) (ch8 : Nat → Nat → Nat) (rodata : Array (BitVec 64)) (i : Instr)
    (st : State α) (h : st.err = true) : (execChB V ch ch8 rodata i st).err = true := by
  cases hh : st.halted
  · cases he : i.isE8
    · rw [execChB_not_e8 V ch ch8 rodata i _ he]; exact err_execCh V ch rodata i st h
    · cases i <;> simp [Instr.isE8] at he
      case vsetvlie8 d a lmul =>
        simp only [execChB, hh, Bool.false_eq_true, ↓reduceIte]
        split
        · show (setR st d _).err = true
          unfold setR; split <;> exact h
        · rfl
      case vle8 d base =>
        by_cases h8 : st.vl % 8 = 0
        · rw [execChB_vle8_words V ch ch8 rodata d base _ h8]; exact err_exec V rodata _ st h
        · simp only [execChB, hh, Bool.false_eq_true, ↓reduceIte, h8, withAddr]
          split
          · split
            · split
              · show (setGroup V st d _ _).err = true
                rw [setGroup_err]; exact h
              · rfl
            · rfl
          · rfl
      case vse8 src base =>
        by_cases h8 : st.vl % 8 = 0
        · rw [execChB_vse8_words V ch ch8 rodata src base _ h8]; exact err_exec V rodata _ st h
        · simp only [execChB, hh, Bool.false_eq_true, ↓reduceIte, h8, withAddr]
          split
          · split
            · split
              · split
                · rename_i hs
                  show (_ : State α).err = true
                  rw [show ∀ s' : State α, (next s').err = s'.err from fun _ => rfl, storeBytes_err _ _ _ _ _ _ hs]; exact h
                · rfl
              · rfl
            · rfl
          · rfl
  · rw [execChB_halted V ch ch8 rodata i st hh]; exact h

/-- **RISC-V with the vector-length choices `ch` (at `vsetvli … e64`) and `ch8` (at `vsetvli … e8, m<k>`),
and byte copies of any length.**  Meant for `LegalVl V ch`, `LegalVl8 V ch8`: every behaviour RVV 1.0
allows at a `vsetvli`. -/
@[reducible] def isaChB (V : Nat) (ch : Nat → Nat) (ch8 : Nat → Nat → Nat) : Isa where
  Instr := Instr
  nop := .nop
  exec := fun rodata i s => execChB V ch ch8 rodata i s
  exec_map := fun f hf rodata i st hne => execChB_map hf V ch ch8 rodata i st hne
  err_exec := fun rodata i st h => err_execChB V ch ch8 rodata i st h

/-- A program without `e8` instructions runs in `isaChB` as in `isaCh`. -/
theorem run_chB_no_e8 (V : Nat) (ch : Nat → Nat) (ch8 : Nat → Nat → Nat) (rodata : Array (BitVec 64)) (prog : Array Instr)
    (h : ∀ p, (prog.getD p .nop).isE8 = false) :
    ∀ (n : Nat) (s : State α), (isaChB V ch ch8).run rodata prog n s = (isaCh V ch).run rodata prog n s := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    show (if s.halted then s else (isaChB V ch ch8).run rodata prog n (execChB V ch ch8 rodata (prog.getD s.pc .nop) s)) =
      (if s.halted then s else (isaCh V ch).run rodata prog n (execCh V ch rodata (prog.getD s.pc .nop) s))
    rw [execChB_not_e8 V ch ch8 rodata _ s (h s.pc), ih]

end Keccaktree.Asm.Riscv
