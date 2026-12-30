import Keccaktree.Asm.LibShapes3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
/-!
# The dispatcher `src/keccaktree.c`

A model of the runtime dispatch (source: `src/keccaktree.c` at main 4913aa0):
`keccaktree_detect` reads what the CPU reports about itself and returns a kernel;
`keccaktree_init(NULL)` stores the result, `keccaktree_hash(out, in, count)` calls it with the
same arguments.  Nothing is timed any more: the selection is a decision tree over the feature
bits and the CPU identification (x86-64: vendor, family, model, hybrid flag, core type; AArch64:
MIDR implementer and part; RISC-V: `riscv_hwprobe` and `vlenb`).

**Modelled**: that decision tree for x86-64, AArch64 and RISC-V, with the CPU's report as a
parameter (`X86Cpu`, `ArmCpu`, `RvCpu`), and `hash_ptr` under first calls, `keccaktree_init` and
user overrides.
**Trusted / out of the model**: the C compiler and the calling convention (argument registers,
`call` through `hash_ptr`), the CPU's report and its reading (`cpuid`, `xgetbv`, `getauxval`,
`mrs MIDR_EL1`, `sysctlbyname`, `riscv_hwprobe`, `csrr vlenb`), the extensions each kernel
executes (`needsX86`, `needsArm`, `needsRv`), user `override` functions (called as given), the
memory-model assumption for concurrent first calls (an aligned 8-byte plain store or load of
`hash_ptr` is not torn), and the Go bindings' copy of the same rules (`bindings_*.go`).
**`keccaktree_keccak256_avx2_hybrid`** (`rdpid`, a byte table, `cpuid` leaf 1AH, then a tail call of
avx2_x8 or avx2_x6 with the arguments untouched) is a kernel of the x86 table (`x86Shape3`): its
machine code is verified for any table contents and any `rdpid` / `cpuid` results
(`Kernels/Avx2Hybrid/Lib.lean`); `Impl.hybrid` is a library run of that symbol.
keccak320 (`keccaktree_detect320`) picks the twin of the same kernel; the twins are not verified.

**Proved**:
* `detectX86_sound`, `detectArm_sound`, `detectRv_sound`: the selected implementation is the
  portable C kernel, the hybrid dispatcher, or a kernel of the library table of that instruction
  set, and the CPU reports every extension the kernel *and every kernel it may tail-call* needs
  (`needsX86_closed`, …); for the hybrid dispatcher: RDPID, CPUID leaf 1AH, and the extensions of
  both of its targets.
* `reachable`, `hash_x86_reachable`: after any interleaving of first calls, `keccaktree_init` and
  user overrides, `hash_ptr` is `init_and_hash`, the portable kernel, a user override, the hybrid
  dispatcher, or a library kernel the CPU supports.
* `hash_x86` / `hash_arm` / `hash_rv`: with the kernels' all-count theorems in a table of the
  library's shape, every `keccaktree_hash(out, in, count)` after `keccaktree_init(NULL)` is the
  portable C kernel (`Proof.hashC_spec`) or a library run that writes every node's digest
  (`LibOk`); the hybrid dispatcher is one of the library's kernels.
-/
namespace Keccaktree.Dispatch
open Keccaktree.Asm Keccaktree.Asm.X86 Keccaktree.Asm.LibX86 Keccaktree.Asm.LibTable Keccaktree.Asm.Library

/-- What `hash_ptr` points to. -/
inductive Impl where
  | generic
  /-- `keccaktree_keccak256_avx2_hybrid`: every call tail-calls avx2_x8 or avx2_x6 (a kernel of `x86Shape3`) -/
  | hybrid
  | kernel (sym : String)
  deriving DecidableEq, Repr

/-! ## x86-64 -/

/-- The CPU's report, as `keccaktree_detect` reads it: CPUID.0 (maximum leaf, vendor string),
CPUID.1 (OSXSAVE; display family and model as the C computes them), XGETBV(0), CPUID.7.0
(EBX: BMI1, BMI2, AVX2, AVX512F, AVX512VL, AVX512BW; ECX: RDPID; EDX: hybrid) and, where it
exists, CPUID.1AH (EAX[31:24] = 20H: an Atom core). -/
structure X86Cpu where
  maxLeaf : Nat
  /-- "GenuineIntel" -/
  intel : Bool
  /-- "AuthenticAMD" or "HygonGenuine" -/
  amd : Bool
  osxsave : Bool
  family : Nat
  model : Nat
  xcr0 : Nat
  bmi1 : Bool
  bmi2 : Bool
  avx2 : Bool
  avx512f : Bool
  avx512vl : Bool
  avx512bw : Bool
  rdpid : Bool
  hybrid : Bool
  /-- CPUID.1AH:EAX[31:24] = 20H (read only when `maxLeaf ≥ 1AH`) -/
  atom : Bool

def X86Cpu.osYmm (c : X86Cpu) : Bool := c.xcr0 &&& 0x6 == 0x6
def X86Cpu.osZmm (c : X86Cpu) : Bool := c.xcr0 &&& 0xe6 == 0xe6
def X86Cpu.bmi (c : X86Cpu) : Bool := c.bmi1 && c.bmi2
def X86Cpu.avx512 (c : X86Cpu) : Bool := c.avx512f && c.avx512vl && c.avx512bw
def X86Cpu.leaf1a (c : X86Cpu) : Bool := decide (c.maxLeaf ≥ 0x1a)

/-- Intel client cores with one 512-bit ALU port (Cannon, Ice, Tiger, Rocket Lake). -/
def vlModels : List Nat := [0x66, 0x7d, 0x7e, 0x8c, 0x8d, 0xa7]

/-- `keccaktree_detect` on x86-64. -/
def detectX86 (c : X86Cpu) : Impl :=
  if decide (c.maxLeaf < 7) || !c.osxsave then .generic
  else if !c.bmi1 || !c.bmi2 then .generic
  else if c.osZmm && c.avx512f && c.avx512vl && c.avx512bw then
    if c.amd && decide (c.family = 0x19) then .kernel (sym "avx512_x9d")
    else if c.intel && decide (c.family = 6) && decide (c.model ∈ vlModels) then .kernel (sym "avx512vl_x4")
    else if c.intel then .kernel (sym "avx512_x8")
    else .kernel (sym "avx512_x8d")
  else if c.osYmm && c.avx2 then
    if c.hybrid && c.rdpid && c.leaf1a then .hybrid
    else if c.amd && decide (c.family = 0x19) then .kernel (sym "avx2_x9")
    else if c.amd && decide (c.family > 0x19) then .kernel (sym "avx2_x10")
    else if c.intel && !c.hybrid then
      if c.leaf1a && c.atom then .kernel (sym "avx2_x6") else .kernel (sym "avx2_x8")
    else .kernel (sym "avx2_x5")
  else .kernel (sym "x86_x1")

/-- The instruction-set extensions a kernel executes (its own code; tail targets separately):
BMI1/BMI2 (`andn`, `rorx`) in every kernel; AVX2 with the ymm state enabled; AVX-512 F + VL + BW
with the zmm state enabled. -/
def needsX86 (k : String) (zmm ymm a2 a512 bmi : Bool) : Bool :=
  if k = sym "x86_x1" then bmi
  else if k ∈ [sym "avx2_x2", sym "avx2_x4", sym "avx2_x5", sym "avx2_x6", sym "avx2_x8", sym "avx2_x9", sym "avx2_x10"]
    then ymm && a2 && bmi
  else if k ∈ [sym "avx512vl_x4", sym "avx512vl_x4d", sym "avx512_x8", sym "avx512_x8d", sym "avx512_x9", sym "avx512_x9d"]
    then zmm && a512 && bmi
  else false

def X86Cpu.needs (c : X86Cpu) (k : String) : Bool := needsX86 k c.osZmm c.osYmm c.avx2 c.avx512 c.bmi

/-- Tail calls never need more than the caller: every target's needs follow from the caller's. -/
theorem needsX86_closed : ∀ e ∈ x86Shape2, ∀ t ∈ e.2.2, ∀ zmm ymm a2 a512 bmi : Bool,
    needsX86 e.1 zmm ymm a2 a512 bmi = true → needsX86 t zmm ymm a2 a512 bmi = true := by
  decide

def x86Names : List String := x86Shape2.map (·.1)

/-- The two kernels `keccaktree_keccak256_avx2_hybrid` tail-calls. -/
def hybridTargets : List String := [sym "avx2_x8", sym "avx2_x6"]

/-- What the hybrid dispatcher needs: RDPID and CPUID leaf 1AH for itself, and both targets. -/
def X86Cpu.hybridOk (c : X86Cpu) : Prop :=
  c.rdpid = true ∧ c.leaf1a = true ∧ ∀ t ∈ hybridTargets, t ∈ x86Names ∧ c.needs t = true

/-- **The x86 selection is sound**: the portable kernel, the hybrid dispatcher on a CPU that
supports it and both of its targets, or a library kernel whose extensions (and its tail targets'
extensions, `needsX86_closed`) the CPU reports. -/
theorem detectX86_sound (c : X86Cpu) :
    detectX86 c = .generic ∨ (detectX86 c = .hybrid ∧ c.hybridOk) ∨
    ∃ k, detectX86 c = .kernel k ∧ k ∈ x86Names ∧ c.needs k = true := by
  unfold detectX86
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  rename_i h0 hb
  have hbmi : c.bmi = true := by
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hb
    simp [X86Cpu.bmi, hb.1, hb.2]
  split
  · rename_i hz
    simp only [Bool.and_eq_true] at hz
    have h512 : c.avx512 = true := by simp [X86Cpu.avx512, hz.1.1.2, hz.1.2, hz.2]
    right; right
    repeat' split
    all_goals exact ⟨_, rfl, by decide, by simp [X86Cpu.needs, needsX86, sym, hz.1.1.1, h512, hbmi]⟩
  split
  · rename_i hz hy
    simp only [Bool.and_eq_true] at hy
    split
    · rename_i hh
      simp only [Bool.and_eq_true] at hh
      right; left
      refine ⟨rfl, hh.1.2, hh.2, ?_⟩
      intro t ht
      simp only [hybridTargets, List.mem_cons, List.mem_nil_iff, or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨by decide, by simp [X86Cpu.needs, needsX86, sym, hy.1, hy.2, hbmi]⟩
      · exact ⟨by decide, by simp [X86Cpu.needs, needsX86, sym, hy.1, hy.2, hbmi]⟩
    right; right
    repeat' split
    all_goals exact ⟨_, rfl, by decide, by simp [X86Cpu.needs, needsX86, sym, hy.1, hy.2, hbmi]⟩
  · right; right
    exact ⟨_, rfl, by decide, by simp [X86Cpu.needs, needsX86, sym, hbmi]⟩

/-- A name of the shape is the name of a kernel of a table of that shape. -/
theorem mem_table_of_name {isa : Isa} {EntryAt : String → Nat → Nat → (Int → BitVec 64) → State (BitVec 64) → Prop}
    (T : Table isa EntryAt Digest) (sh : List (String × Nat × List String)) (hT : T.shape = sh) (k : String)
    (hk : k ∈ sh.map (·.1)) : ∃ K ∈ T, K.name = k := by
  rw [← hT] at hk
  simp only [Table.shape, List.map_map, List.mem_map, Function.comp_def] at hk
  obtain ⟨K, hK, rfl⟩ := hk
  exact ⟨K, hK, rfl⟩


/-- **`keccaktree_hash` on x86-64 is correct.**  After `keccaktree_init(NULL)`, `hash_ptr` is the
portable C kernel — whose batch contract is `Proof.hashC_spec` —, the hybrid dispatcher, or one of the
fourteen other kernels `K` of the table (shape `x86Shape3`).  From the x86 entry state of
`keccaktree_hash(out, in, count)` (`EntryX86`, offset 0: the arguments are passed through) the library
run of `K` writes every node's digest without a model fault.  The hybrid dispatcher is the table's
kernel `keccaktree_keccak256_avx2_hybrid` (machine code verified for any table contents and any
`rdpid` / `cpuid` results); the CPU supports it (RDPID, CPUID leaf 1AH) and both kernels it tail-calls. -/
theorem hash_x86 (T : Table X86.isa EntryX86 Digest) (hT : T.shape = x86Shape3) (c : X86Cpu) :
    detectX86 c = .generic ∨
    (detectX86 c = .hybrid ∧ c.rdpid = true ∧ c.leaf1a = true ∧ (∀ t ∈ hybridTargets, c.needs t = true) ∧
      ∃ K ∈ T, K.name = sym "avx2_hybrid" ∧ ∀ (count : Nat) (input : Int → BitVec 64) (S : State (BitVec 64)),
        EntryX86 K.name 0 count input S → LibOk T K 0 count input S) ∨
    ∃ K ∈ T, detectX86 c = .kernel K.name ∧ c.needs K.name = true ∧
      ∀ (count : Nat) (input : Int → BitVec 64) (S : State (BitVec 64)),
        EntryX86 K.name 0 count input S → LibOk T K 0 count input S := by
  rcases detectX86_sound c with h | ⟨h, hr, hl, ht⟩ | ⟨k, hk, hmem, hneeds⟩
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨h, hr, hl, fun t htm => (ht t htm).2, ?_⟩)
    obtain ⟨K, hK, hname⟩ := mem_table_of_name T x86Shape3 hT (sym "avx2_hybrid") (by decide)
    exact ⟨K, hK, hname, fun count input S hS => lib_x86_3 T hT K hK 0 count input S hS⟩
  · refine Or.inr (Or.inr ?_)
    have hmem3 : k ∈ x86Shape3.map (·.1) := by
      simp only [x86Shape3, List.map_append, List.mem_append]; exact Or.inl hmem
    obtain ⟨K, hK, hname⟩ := mem_table_of_name T x86Shape3 hT k hmem3
    subst hname
    exact ⟨K, hK, hk, hneeds, fun count input S hS => lib_x86_3 T hT K hK 0 count input S hS⟩

/-! ## User overrides and concurrent first calls (x86-64)

**Memory-model assumption for concurrent first calls**: `hash_ptr` is a plain global written
without synchronisation (`hash_ptr = keccaktree_detect()` in `init_and_hash`, `keccaktree_init`).
C11 calls such races undefined; we assume what the supported compilers emit and the hardware
gives for an aligned 8-byte plain store and load (x86-64: atomic; AArch64 and RISC-V: single-copy
atomic): a load returns one of the values stored, never a torn mix.  Under that assumption a run
is an interleaving of whole-value events (`Event`).  Detection is now a function of the CPU's
report alone, so every thread's detection stores the same value.
-/

/-- What `hash_ptr` holds: `init_and_hash` (detect on first call), or an implementation. -/
abbrev Ptr := Option Impl

/-- Whole-value writes to `hash_ptr` (any thread, any order). -/
inductive Event where
  /-- a detection finished and stored its result -/
  | detectStore
  /-- `keccaktree_init(f)` with a non-null override -/
  | override (f : Impl)

def applyEvent (c : X86Cpu) (_p : Ptr) : Event → Ptr
  | .detectStore => some (detectX86 c)
  | .override f => some f

def overrides : List Event → List Impl
  | [] => []
  | .override f :: es => f :: overrides es
  | _ :: es => overrides es

/-- The values `hash_ptr` may hold: `init_and_hash`, the result of the detection, or one of the
user's overrides `ovs`. -/
def GoodPtr (c : X86Cpu) (ovs : List Impl) (p : Ptr) : Prop :=
  p = none ∨ p = some (detectX86 c) ∨ ∃ f ∈ ovs, p = some f

/-- **Every observable `hash_ptr`**, after any interleaving of whole-value events. -/
theorem reachable (c : X86Cpu) :
    ∀ (es : List Event) (p : Ptr) (ovs : List Impl), GoodPtr c ovs p →
      GoodPtr c (ovs ++ overrides es) (es.foldl (applyEvent c) p)
  | [], p, ovs, h => by simpa [overrides] using h
  | e :: es, p, ovs, h => by
    simp only [List.foldl_cons]
    cases e with
    | detectStore =>
      have := reachable c es (applyEvent c p .detectStore) ovs (Or.inr (Or.inl rfl))
      simpa [overrides] using this
    | override f =>
      have h1 : GoodPtr c (ovs ++ [f]) (applyEvent c p (.override f)) :=
        Or.inr (Or.inr ⟨f, by simp, rfl⟩)
      have := reachable c es _ _ h1
      simpa [overrides, List.append_assoc] using this

/-- **`keccaktree_hash` in any reachable state** (any interleaving of first calls and
`keccaktree_init`; under the memory-model assumption above): the call runs `init_and_hash` (a
detection, then its result), a user override (outside the library), or the detection's result,
for which `hash_x86` holds. -/
theorem hash_x86_reachable (c : X86Cpu) (es : List Event) :
    let p := es.foldl (applyEvent c) none
    p = none ∨ p = some (detectX86 c) ∨ ∃ f ∈ overrides es, p = some f := by
  have h := reachable c es none [] (Or.inl rfl)
  simpa [GoodPtr] using h

/-! ## AArch64 -/

inductive Os where
  | linux | apple | other
  deriving DecidableEq, Repr

/-- The report: FEAT_SHA3 (`HWCAP_SHA3`, or the `hw.optional` sysctls on macOS), `HWCAP_CPUID`
(Linux emulates `mrs MIDR_EL1` from user space) with the MIDR implementer and part fields, and
whether the C library's headers define `HWCAP_SHA3` / `HWCAP_CPUID`. -/
structure ArmCpu where
  os : Os
  sha3 : Bool
  hwcapSha3Defined : Bool
  cpuid : Bool
  hwcapCpuidDefined : Bool
  implementer : Nat
  part : Nat

/-- The implementer the C code sees: 0 unless `HWCAP_CPUID` is defined and set. -/
def ArmCpu.impl (c : ArmCpu) : Nat := if c.hwcapCpuidDefined && c.cpuid then c.implementer else 0
def ArmCpu.prt (c : ArmCpu) : Nat := if c.hwcapCpuidDefined && c.cpuid then c.part else 0

/-- `keccaktree_detect` on AArch64. -/
def detectArm (c : ArmCpu) : Impl :=
  match c.os with
  | .apple => if c.sha3 then .kernel (sym "sha3_x3r") else .kernel (sym "neon_x2")
  | .linux =>
    if c.hwcapSha3Defined && c.sha3 then
      if c.impl = 0x41 then
        if c.prt ∈ [0xd84, 0xd83, 0xd82, 0xd85] then .kernel (sym "sha3_x3u")
        else if c.prt ∈ [0xd4f, 0xd4e] then .kernel (sym "sha3_x3s")
        else .kernel (sym "sha3_x3")
      else if c.impl = 0x61 then .kernel (sym "sha3_x3r") else .kernel (sym "sha3_x2")
    else if c.impl = 0x41 ∧ c.prt ∈ [0xd0c, 0xd0b] then .kernel (sym "neon_x3")
    else .kernel (sym "neon_x2")
  | .other => .generic

/-- FEAT_SHA3 for the sha3 kernels; the others use the base architecture (Advanced SIMD is
mandatory for the AArch64 Linux and macOS ABIs: the C code does not test it). -/
def needsArm (k : String) (sha3 : Bool) : Bool :=
  if k ∈ [sym "sha3_x2", sym "sha3_x3", sym "sha3_x3r", sym "sha3_x3u", sym "sha3_x3s"] then sha3
  else k ∈ armShape2.map (·.1)

theorem needsArm_closed : ∀ e ∈ armShape2, ∀ t ∈ e.2.2, ∀ sha3 : Bool,
    needsArm e.1 sha3 = true → needsArm t sha3 = true := by
  decide

theorem detectArm_sound (c : ArmCpu) :
    detectArm c = .generic ∨ ∃ k, detectArm c = .kernel k ∧ k ∈ armShape2.map (·.1) ∧ needsArm k c.sha3 = true := by
  unfold detectArm
  split
  · split
    · rename_i h; right; exact ⟨_, rfl, by decide, by simp [needsArm, sym, h]⟩
    · right; exact ⟨_, rfl, by decide, by simp [needsArm, sym, armShape2]⟩
  · split
    · rename_i h; simp only [Bool.and_eq_true] at h; right
      repeat' split
      all_goals exact ⟨_, rfl, by decide, by simp [needsArm, sym, h.2]⟩
    · right
      split
      · exact ⟨_, rfl, by decide, by simp [needsArm, sym, armShape2]⟩
      · exact ⟨_, rfl, by decide, by simp [needsArm, sym, armShape2]⟩
  · exact Or.inl rfl

theorem hash_arm (T : Table Arm.isa EntryArm Digest) (hT : T.shape = armShape2) (c : ArmCpu) :
    detectArm c = .generic ∨
    ∃ K ∈ T, detectArm c = .kernel K.name ∧ needsArm K.name c.sha3 = true ∧
      ∀ (count : Nat) (input : Int → BitVec 64) (S : State (BitVec 64)),
        EntryArm K.name 0 count input S → LibOk T K 0 count input S := by
  rcases detectArm_sound c with h | ⟨k, hk, hmem, hneeds⟩
  · exact Or.inl h
  · right
    obtain ⟨K, hK, hname⟩ := mem_table_of_name T armShape2 hT k hmem
    subst hname
    exact ⟨K, hK, hk, hneeds, fun count input S hS => lib_arm_2 T hT K hK 0 count input S hS⟩

/-! ## RISC-V -/

/-- The report: `riscv_hwprobe` (Linux; IMA_EXT_0: V, Zbb, Zvkb) and the `vlenb` CSR. -/
structure RvCpu where
  linux : Bool
  hwprobeOk : Bool
  extV : Bool
  extZbb : Bool
  extZvkb : Bool
  vlenb : Nat

/-- `ext` is 0 unless the probe succeeded; `vlenb` is read only when it reports V. -/
def RvCpu.probed (c : RvCpu) : Bool := c.linux && c.hwprobeOk
def RvCpu.vl (c : RvCpu) : Nat := if c.probed && c.extV then c.vlenb else 0
def RvCpu.v (c : RvCpu) : Bool := c.probed && c.extV && decide (c.vl ≥ 16)
def RvCpu.zbb (c : RvCpu) : Bool := c.probed && c.extZbb
def RvCpu.zvkb (c : RvCpu) : Bool := c.probed && c.extZvkb

/-- `keccaktree_riscv_select(ext, vlenb)`. -/
def detectRv (c : RvCpu) : Impl :=
  if c.v && c.zvkb then .kernel (sym "rvv_zvkb")
  else if c.v && decide (c.vl ≥ 32) then .kernel (sym "rvv")
  else if c.zbb then .kernel (sym "zbb_x1")
  else if c.v then .kernel (sym "rvv")
  else .kernel (sym "rv64_x1")

def needsRv (k : String) (zbb v zvkb : Bool) : Bool :=
  if k = sym "rv64_x1" then true else if k = sym "zbb_x1" then zbb
  else if k = sym "rvv" then v else if k = sym "rvv_zvkb" then v && zvkb else false

/-- RISC-V: a library kernel the CPU supports; the vector kernels only with `VLEN ≥ 128`
(`vlenb ≥ 16`), and their proofs are per vector length (`lib_rv vlmax`, `vlmax = vlenb / 8`,
proved for `vlmax ∈ {2, 4, 8}`). -/
theorem detectRv_sound (c : RvCpu) :
    ∃ k, detectRv c = .kernel k ∧ k ∈ rvShape.map (·.1) ∧ needsRv k c.zbb c.v c.zvkb = true := by
  unfold detectRv
  repeat' split
  all_goals (rename_i h; first
    | exact ⟨_, rfl, by decide, by simp_all [needsRv, sym]⟩
    | exact ⟨_, rfl, by decide, by simp [needsRv, sym]⟩)

theorem hash_rv (vlmax : Nat) (T : Table (Riscv.isa vlmax) EntryRv Digest) (hT : T.shape = rvShape) (c : RvCpu) :
    ∃ K ∈ T, detectRv c = .kernel K.name ∧ needsRv K.name c.zbb c.v c.zvkb = true ∧
      ∀ (count : Nat) (input : Int → BitVec 64) (S : State (BitVec 64)),
        EntryRv K.name 0 count input S → LibOk T K 0 count input S := by
  obtain ⟨k, hk, hmem, hneeds⟩ := detectRv_sound c
  obtain ⟨K, hK, hname⟩ := mem_table_of_name T rvShape hT k hmem
  subst hname
  exact ⟨K, hK, hk, hneeds, fun count input S hS => lib_rv vlmax T hT K hK 0 count input S hS⟩

end Keccaktree.Dispatch
