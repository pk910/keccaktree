# keccaktree

keccaktree is a keccak256 library optimized for Merkle tree computation. It is
a drop-in replacement for [hashtree](https://github.com/OffchainLabs/hashtree)
and its Go bindings: same calls, same chunk layout, only the hash changes from
SHA256 to Ethereum keccak256 (padding `0x01`, not NIST SHA3-256). It also
hashes trees with 40-byte digests, see [keccak320](#keccak320).

```c
void keccaktree_hash(unsigned char *output, const unsigned char *input, uint64_t count);
```

`input` holds `count` chunks of 64 bytes, `output` receives the `count`
32-byte digests, `digest[i] = keccak256(input[64*i .. 64*i+63])`. `output`
may alias `input` for in-place layer reduction. As in hashtree, there are no
length checks. Define `KECCAKTREE_HASHTREE_COMPAT` before including
`keccaktree.h` to get the `hashtree_*` names.

The first call picks the kernel from what the CPU reports about itself: the
feature bits (CPUID, `AT_HWCAP`, `hw.optional` sysctl, `riscv_hwprobe`) decide
which kernels can run, and where several can, the vendor, family and core type
(CPUID, `MIDR_EL1`) pick the one measured fastest on that core. Nothing is run
or timed: detection costs a few CPUID reads (about 2 µs) and gives the same
answer in every process. `keccaktree_init(fn)` sets a kernel explicitly.

On x86-64 CPUs with two kinds of cores (Intel P- and E-cores) no single AVX2
kernel fits: `avx2_x8` is 32% slower than `avx2_x6` on an E-core, `avx2_x6`
54% slower than `avx2_x8` on a P-core (Core i9-14900K). There the selected
kernel is `avx2_hybrid`, a dispatcher that reads the current logical CPU with
`rdpid` on every call and jumps to the kernel of that core's type, which it
learns from CPUID leaf 1AH the first time it sees each CPU.

| CPU | Kernel |
|---|---|
| AVX-512, AMD Zen 4 | `avx512_x9d` |
| AVX-512, Intel Ice / Tiger / Rocket Lake client | `avx512vl_x4` |
| AVX-512, every other Intel core (Skylake-SP to Granite Rapids) | `avx512_x8` |
| AVX-512, everything else (Zen 5) | `avx512_x8d` |
| AVX2, P- and E-cores | `avx2_hybrid` (`avx2_x8` / `avx2_x6` per core) |
| AVX2, AMD Zen 3 (and Zen 4 with AVX-512 hidden) | `avx2_x9` |
| AVX2, AMD Zen 5 with AVX-512 hidden | `avx2_x10` |
| AVX2, Intel | `avx2_x8`, Atom cores `avx2_x6` |
| AVX2, everything else (Zen 1, Zen 2, Hygon, other vendors) | `avx2_x5` (the fastest on Zen 1 and Zen 2; at most 14% behind the best kernel on Zen 3, Zen 5, Raptor Cove and Gracemont) |
| BMI1 + BMI2 only | `x86_x1` |
| FEAT_SHA3, Neoverse V3, V3AE, Cortex-X4, X925 | `sha3_x3u` |
| FEAT_SHA3, Neoverse V2, Cortex-X3 | `sha3_x3s` |
| FEAT_SHA3, other Arm Ltd cores / Apple cores / others | `sha3_x3` / `sha3_x3r` / `sha3_x2` |
| AArch64, Neoverse N1 and Cortex-A76 / others | `neon_x3` / `neon_x2` |
| RISC-V | `rvv_zvkb` with Zvkb, `rvv` from VLEN 256 on, else `zbb_x1`, `rvv`, `rv64_x1` |

## Kernels

All kernels are hand-written assembly in `src/`, one `.S` per kernel on shared
round and frame macros (`.inc`). The header of each file explains its design.

| Platform | Kernels | ns per 64-byte chunk |
|---|---|---|
| x86-64 AVX-512 (F, VL, BW) + BMI2 | `avx512_x9d`, `avx512_x8d`, `avx512vl_x4d`: the D-form rounds, all 25 lanes in registers and 35 instead of 60 vpternlogq per round, for cores that run a ternlog on fresh operands at half rate or count macro-ops (Zen 4: x9d 43 ns, 1.17x avx512_x9; Zen 5: x8d 21 ns, 1.19x avx512_x8); `avx512_x9` (avx512_x8 plus one node in the integer registers), `avx512_x8` (Ice Lake: two 512-bit ports count ALU ops), `avx512vl_x4` (cores with one 512-bit port); four-round loop bodies | 21 (Zen 5), 43 (Zen 4), 42 (Ice Lake; hashtree avx512_x16: 18) |
| x86-64 AVX2 (hybrid) | `avx2_x10`, `avx2_x9`, `avx2_x6`, `avx2_x5`: the AVX2 batches plus one or two nodes hashed in the integer registers (rorx, andn) in the gaps of the vector rounds; picked where the integer ALUs are separate from the vector pipes (Zen 1, Zen 2: x5, Zen 3: x9, Gracemont: x6) | 82 (Zen 3, avx2_x9), 116 (Zen 2, avx2_x5) |
| x86-64 AVX2 | `avx2_x8`, `avx2_x4`, `avx2_x2` (calls of 2 nodes from `avx2_x10`) | 85 (Zen 3, avx2_x8) |
| x86-64 | `x86_x1` (a single node in the integer registers; the single-node tail of every AVX-512 and AVX2 kernel) | 219 (Zen 3; hashtree shani: 44) |
| AArch64 FEAT_SHA3 | `sha3_x3` (Neoverse N2, V1), `sha3_x3u` (Neoverse V3: every chi a BCAX), `sha3_x3s` (Neoverse V2: every chi a BIC + EOR), `sha3_x3r` (Apple), `sha3_x2` | 51 (Neoverse V3, Graviton5), 82 (Neoverse V3, Cobalt 200), 116 (Neoverse V2), 122 (Neoverse N2), 66 (Apple M1) |
| AArch64 | `neon_x3` (Neoverse N1), `scalar_x1`, `neon_x2` | 216 (Neoverse N1; hashtree neon_x4: 257) |
| RISC-V 64 | `rvv_zvkb`, `rvv`, `zbb_x1`, `rv64_x1` | not measured on hardware |
| any | `generic` (portable C, lane-complemented rounds) | 220 (Zen 3), 350 (Neoverse N1) |

Every x86-64 assembly kernel requires BMI1 and BMI2 (`x86_x1` uses `andn`
and `rorx`; the AVX-512 and AVX2 kernels through their `x86_x1` tail and the
hybrids' scalar nodes), besides the vector extension of its row; every
AVX2 CPU has them, but a hypervisor can hide them, and then the portable C
runs (about 220 ns per chunk on Zen 3).

Every kernel can also be called directly (`keccaktree_keccak256_<kernel>`).
Calling a kernel on a CPU that does not support it is undefined behavior.

## keccak320

For trees with 40-byte digests the library has the same sponge squeezed for
40 bytes instead of 32. As built by default it is SHAKE256 (FIPS 202) with 40
bytes of output:

```c
void keccaktree_hash320(unsigned char *output, const unsigned char *input, uint64_t count);
```

`input` holds `count` chunks of 80 bytes (two 40-byte children), `output`
receives the `count` 40-byte digests. It is still one Keccak-f[1600]
permutation per node; ten lanes are absorbed instead of eight and five
squeezed instead of four, and the byte after the data is SHAKE's `0x1f`
instead of the `0x01` of keccak256.

Every kernel is built a second time as its keccak320 twin
(`keccaktree_keccak320_<kernel>`, from the same source: `src/keccak320_<kernel>.S`
defines `KT320` and includes the keccak256 file), and `keccaktree_init320`,
`keccaktree_detect320` and the selection work as for keccak256: the twin of
the kernel in the table above is used. The two hashes are selected
independently. A twin differs from its kernel in the load, the store and
round 0, which is the full round instead of the sparse one: on a Raptor Cove
P-core `avx2_x8` takes 74.0 ns per 80-byte node against 73.5 ns per 64-byte
node. The selection rules were measured with keccak256 only.

The two parameters of the sponge are build-time constants
(`src/keccak_variant.h`), because the specification this was written for had
not fixed them:

- `KT320_DS`, the domain byte absorbed after the data
  (`make KT320_DS=0x01`):
  - `0x1f` (default): SHAKE. At rate 136 `keccak320(x)` is `SHAKE256(x)` with
    40 bytes of output, which any SHA-3 library can check.
  - `0x01`: the padding of keccak256. At rate 136 the first 32 bytes of
    `keccak320(x)` are `keccak256(x)`.
  - `0x06`: SHA-3's.
- `KT320_RATE`, the rate in bytes (`make KT320_RATE=120`):
  - `136` (default): the sponge of SHAKE256 and keccak256, capacity 512.
  - `120`: capacity 640, twice the digest size as in the Keccak-n family.

`keccaktree_keccak320_domain()` and `keccaktree_keccak320_rate()` return the
ones a library was built with. The prebuilt libraries and the Go code
(`Keccak320Domain`, `Keccak320Rate`) use `0x1f` and 136.

## Building

The only build dependency is a GCC or clang compatible compiler and assembler.

```shell
make          # build/lib/libkeccaktree.a, build/test, build/bench
make test && ./build/test
make bench && ./build/bench
make bench HASHTREE=1 HASHTREE_DIR=/path/to/hashtree   # also bench hashtree (built in build/)
```

Cross compile with `CC`, e.g. `CC=aarch64-linux-gnu-gcc make` or
`CC=x86_64-w64-mingw32-gcc make test`.

## Bindings

Prebuilt static libraries for linux amd64/arm64/riscv64, darwin arm64 and
windows amd64 are in [`lib/`](lib/README.md). They are built reproducibly
in a pinned Docker image; CI verifies and attests them. All bindings link these libraries.

- **Go** (`github.com/pk910/keccaktree`): `Hash(digests, chunks)` and
  `HashByteSlice`, with the same signatures and errors as hashtree-bindings,
  so switching is an import change. Without cgo (`CGO_ENABLED=0`, or a
  platform without a prebuilt library) the library is not linked: amd64 then
  runs `x86_x1` as Go assembly (generated from the kernel's source by
  `.github/scripts/gen_x86_x1_goasm.py`; 140 ns per chunk on Raptor Cove, where
  the batch kernels reach 68), everything else a pure-Go fallback (the
  unrolled generic round in Go, 207 ns). `bench/` compares it with hashtree-bindings.
  keccak320: `Hash320(digests, chunks)` on `[40]byte` chunks and
  `HashByteSlice320`, with the twins of the same kernels and fallbacks.
- **Rust** (`Cargo.toml`, `src/lib.rs`): `keccaktree::hash(&mut out, &chunks, count)`
  with the hashtree-rs signature, `hash_in_place`, `hash_chunks`, `Backend`.
  `--features build-from-source` compiles `src/` instead of linking `lib/`.
  keccak320: `hash320`, `hash320_in_place`, `hash320_chunks`, `Backend::hash320`.
- **Nim** (`keccaktree_abi.nimble`): `import keccaktree_abi`, like hashtree's
  `hashtree_abi`. `-d:keccaktreeFromSource` compiles `src/`. keccak320: the
  entry points `keccaktree_hash320` and `keccaktree_init320` only.
- **Java** (`java/`, JNI, Java 11+): `Keccaktree.hash(out, in)`, with offsets,
  in-place and direct `ByteBuffer` variants. `java/build-native.sh` builds
  the JNI library from `lib/`. No keccak320 methods yet.

## Formal verification

`lean/` holds a Lean 4 proof (no Mathlib) that keccaktree computes keccak256 as FIPS 202 defines it:

* the portable kernels, `src/keccak256_generic.c` and the pure-Go `keccak256_1_generic.go`, for every
  64-byte node (`cd lean && lake build`, which CI runs);
* all 24 assembly kernels (x86-64 AVX2/AVX-512, AArch64 scalar/NEON/SHA3, RISC-V scalar/Zbb/RVV/RVV+Zvkb)
  at the machine-code level, on the shipped object code: for every input count, including the hand-overs
  between kernels, and in place (`out = in`); RISC-V also for misaligned buffers;
* the CPU-feature dispatch in `keccaktree.c` only calls kernels the CPU supports.

Not covered: RVV with VLEN ≥ 1024, and misaligned buffers on x86-64 and AArch64. See `lean/README.md`
for the theorems, the trust base and how to check them, and `results/STATUS.md` for the per-kernel
table and the attestation (`#print axioms` of every theorem, `leanchecker` replay).

## Contributing

The libraries in `lib/` are built in a pinned Docker image, and CI fails
unless its own build of `src/` is byte-identical to the committed `lib/`. A
pull request that changes `src/` therefore runs
`.github/scripts/build-libs.sh` (needs docker only) and commits the rebuilt
`lib/`; see [`lib/README.md`](lib/README.md).

`.github/workflows/bench.yml` runs `build/bench` on GitHub's x86-64, Neoverse
N2 and Apple M1 runners. Start it by hand or push to a `bench/**` branch.
