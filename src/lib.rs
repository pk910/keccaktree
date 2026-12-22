//! Rust bindings for keccaktree: batched keccak256 (and keccak320) for Merkle trees.
//!
//! keccaktree hashes many 64-byte nodes (two 32-byte children) at once with
//! hand-written SIMD kernels (AVX-512, AVX2, NEON, Armv8 SHA3). It has the
//! same API as [hashtree](https://github.com/OffchainLabs/hashtree) and its
//! `hashtree-rs` crate, with Ethereum keccak256 (pad `0x01`, not NIST
//! SHA3-256) in place of SHA-256:
//!
//! `digest[i] = keccak256(chunks[64*i .. 64*i + 64])`
//!
//! ```
//! let chunks = [0u8; 64 * 4];          // 4 nodes = 8 children
//! let mut digests = [0u8; 32 * 4];
//! keccaktree::hash(&mut digests, &chunks, 4);
//! ```
//!
//! The kernel for the CPU is picked on the first call (or by [`init`]) from
//! what the CPU reports about itself; nothing is run or timed.
//! [`Backend`] calls one kernel directly, for tests and benchmarks.
//!
//! [`hash320`] and its siblings are the same for keccak320, the Keccak sponge
//! squeezed for 40 bytes (SHAKE256 with 40 bytes of output as built by
//! default): 80-byte nodes (two 40-byte children), 40-byte digests, with a
//! twin of every kernel. See [`keccak320_domain`] and [`keccak320_rate`].
//!
//! ```
//! let chunks = [0u8; 80 * 4];
//! let mut digests = [0u8; 40 * 4];
//! keccaktree::hash320(&mut digests, &chunks, 4);
//! ```

use std::fmt;

/// Raw C API (`src/keccaktree.h`).
pub mod ffi {
    /// `digest[i] = keccak256(input[64*i .. 64*i+64])` for `i < count`;
    /// `output` may alias `input`. The keccak320 functions have the same
    /// type with 80-byte nodes and 40-byte digests.
    pub type HashFn = unsafe extern "C" fn(output: *mut u8, input: *const u8, count: u64);

    extern "C" {
        /// Select the implementation, or detect it from the CPU when `None`.
        pub fn keccaktree_init(override_: Option<HashFn>);
        pub fn keccaktree_hash(output: *mut u8, input: *const u8, count: u64);
        /// The same for keccak320: 80-byte nodes, 40-byte digests.
        pub fn keccaktree_init320(override_: Option<HashFn>);
        pub fn keccaktree_hash320(output: *mut u8, input: *const u8, count: u64);
        /// The rate in bytes of the keccak320 sponge the library was built with.
        pub fn keccaktree_keccak320_rate() -> u32;
        /// The domain byte of the keccak320 sponge the library was built with.
        pub fn keccaktree_keccak320_domain() -> u32;
        pub fn keccaktree_keccak256_generic(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak320_generic(output: *mut u8, input: *const u8, count: u64);
    }

    #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
    extern "C" {
        pub fn keccaktree_keccak256_avx2_x4(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak320_avx2_x4(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak256_avx2_x8(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak320_avx2_x8(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak256_avx2_x5(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak320_avx2_x5(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak256_avx2_x6(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak320_avx2_x6(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak256_avx2_x9(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak320_avx2_x9(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak256_avx2_x10(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak320_avx2_x10(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak256_avx2_x2(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak320_avx2_x2(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak256_x86_x1(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak320_x86_x1(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak256_avx512vl_x4(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak320_avx512vl_x4(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak256_avx512_x8(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak320_avx512_x8(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak256_avx512_x9(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak320_avx512_x9(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak256_avx512vl_x4d(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak320_avx512vl_x4d(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak256_avx512_x8d(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak320_avx512_x8d(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak256_avx512_x9d(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak320_avx512_x9d(output: *mut u8, input: *const u8, count: u64);
    }

    #[cfg(all(keccaktree_asm, target_arch = "aarch64"))]
    extern "C" {
        pub fn keccaktree_keccak256_neon_x2(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak320_neon_x2(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak256_sha3_x2(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak320_sha3_x2(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak256_scalar_x1(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak320_scalar_x1(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak256_sha3_x3(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak320_sha3_x3(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak256_sha3_x3r(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak320_sha3_x3r(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak256_sha3_x3u(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak320_sha3_x3u(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak256_sha3_x3s(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak320_sha3_x3s(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak256_neon_x3(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak320_neon_x3(output: *mut u8, input: *const u8, count: u64);
    }

    #[cfg(all(keccaktree_asm, target_arch = "riscv64"))]
    extern "C" {
        pub fn keccaktree_keccak256_rv64_x1(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak320_rv64_x1(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak256_zbb_x1(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak320_zbb_x1(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak256_rvv(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak320_rvv(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak256_rvv_zvkb(output: *mut u8, input: *const u8, count: u64);
        pub fn keccaktree_keccak320_rvv_zvkb(output: *mut u8, input: *const u8, count: u64);
    }
}

/// Selects the kernel for this CPU now instead of on the first hash call.
/// Optional, and safe to call more than once.
pub fn init() {
    unsafe { ffi::keccaktree_init(None) }
}

#[inline]
fn check(out_len: usize, in_len: usize, count: usize) {
    let need_in = count.checked_mul(64).expect("count overflows");
    assert!(in_len >= need_in, "chunks holds {} bytes, {} nodes need {}", in_len, count, need_in);
    assert!(out_len >= count * 32, "out holds {} bytes, {} digests need {}", out_len, count, count * 32);
}

/// Hashes `count` 64-byte nodes from `chunks` into `count` consecutive
/// 32-byte digests in `out`. Same signature as `hashtree_rs::hash`.
///
/// # Panics
/// If `chunks` is shorter than `64 * count` or `out` shorter than `32 * count`.
pub fn hash(out: &mut [u8], chunks: &[u8], count: usize) {
    check(out.len(), chunks.len(), count);
    unsafe { ffi::keccaktree_hash(out.as_mut_ptr(), chunks.as_ptr(), count as u64) }
}

/// Hashes `count` nodes of `buf` in place: digest `i` overwrites bytes
/// `32*i .. 32*i+32`, so one call reduces a tree layer to the next one in
/// the first half of the buffer.
///
/// # Panics
/// If `buf` is shorter than `64 * count`.
pub fn hash_in_place(buf: &mut [u8], count: usize) {
    check(buf.len(), buf.len(), count);
    let p = buf.as_mut_ptr();
    unsafe { ffi::keccaktree_hash(p, p, count as u64) }
}

/// Hashes pairs of 32-byte children: `digests[i] = keccak256(chunks[2i] || chunks[2i+1])`,
/// like `Hash` in the Go bindings.
///
/// # Panics
/// If `chunks` has an odd length or `digests` holds fewer than `chunks.len() / 2` entries.
pub fn hash_chunks(digests: &mut [[u8; 32]], chunks: &[[u8; 32]]) {
    assert!(chunks.len() & 1 == 0, "odd number of chunks: {}", chunks.len());
    let count = chunks.len() / 2;
    assert!(digests.len() >= count, "{} digests do not fit {} results", digests.len(), count);
    unsafe { ffi::keccaktree_hash(digests.as_mut_ptr().cast(), chunks.as_ptr().cast(), count as u64) }
}

/// Selects the keccak320 kernel for this CPU now instead of on the first
/// [`hash320`] call. Optional, and safe to call more than once.
pub fn init320() {
    unsafe { ffi::keccaktree_init320(None) }
}

/// The rate in bytes of the keccak320 sponge the library was built with:
/// 136, the sponge of SHAKE256 and keccak256, or 120 (capacity 640). It is a
/// build-time constant of the C library (`KT320_RATE`).
pub fn keccak320_rate() -> usize {
    unsafe { ffi::keccaktree_keccak320_rate() as usize }
}

/// The domain byte of the keccak320 sponge the library was built with, the
/// byte absorbed after the data: `0x1f`, SHAKE's (with rate 136 a keccak320
/// digest is SHAKE256 of the node with 40 bytes of output), or `0x01`, the
/// padding of keccak256 (with rate 136 the first 32 bytes are then the
/// keccak256 digest of the same input). It is a build-time constant of the
/// C library (`KT320_DS`).
pub fn keccak320_domain() -> u8 {
    unsafe { ffi::keccaktree_keccak320_domain() as u8 }
}

#[inline]
fn check320(out_len: usize, in_len: usize, count: usize) {
    let need_in = count.checked_mul(80).expect("count overflows");
    assert!(in_len >= need_in, "chunks holds {} bytes, {} nodes need {}", in_len, count, need_in);
    assert!(out_len >= count * 40, "out holds {} bytes, {} digests need {}", out_len, count, count * 40);
}

/// Hashes `count` 80-byte nodes from `chunks` into `count` consecutive
/// 40-byte keccak320 digests in `out`.
///
/// # Panics
/// If `chunks` is shorter than `80 * count` or `out` shorter than `40 * count`.
pub fn hash320(out: &mut [u8], chunks: &[u8], count: usize) {
    check320(out.len(), chunks.len(), count);
    unsafe { ffi::keccaktree_hash320(out.as_mut_ptr(), chunks.as_ptr(), count as u64) }
}

/// Hashes `count` 80-byte nodes of `buf` in place: digest `i` overwrites
/// bytes `40*i .. 40*i+40`.
///
/// # Panics
/// If `buf` is shorter than `80 * count`.
pub fn hash320_in_place(buf: &mut [u8], count: usize) {
    check320(buf.len(), buf.len(), count);
    let p = buf.as_mut_ptr();
    unsafe { ffi::keccaktree_hash320(p, p, count as u64) }
}

/// Hashes pairs of 40-byte children: `digests[i] = keccak320(chunks[2i] || chunks[2i+1])`,
/// like `Hash320` in the Go bindings.
///
/// # Panics
/// If `chunks` has an odd length or `digests` holds fewer than `chunks.len() / 2` entries.
pub fn hash320_chunks(digests: &mut [[u8; 40]], chunks: &[[u8; 40]]) {
    assert!(chunks.len() & 1 == 0, "odd number of chunks: {}", chunks.len());
    let count = chunks.len() / 2;
    assert!(digests.len() >= count, "{} digests do not fit {} results", digests.len(), count);
    unsafe { ffi::keccaktree_hash320(digests.as_mut_ptr().cast(), chunks.as_ptr().cast(), count as u64) }
}

/// One keccaktree kernel. [`Backend::hash`] calls it directly, bypassing the
/// automatic selection; [`Backend::hash320`] calls its keccak320 twin.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[non_exhaustive]
pub enum Backend {
    /// Portable C, one node at a time.
    Generic,
    /// x86-64 AVX2, 4 nodes per batch.
    Avx2X4,
    /// x86-64 AVX2, two interleaved 4-node batches.
    Avx2X8,
    /// x86-64 AVX2 x4 plus one node in the integer registers (BMI1, BMI2).
    Avx2X5,
    Avx2X6,
    /// x86-64 AVX2 x8 plus one node in the integer registers (BMI1, BMI2).
    Avx2X9,
    /// x86-64 AVX2 x8 plus two nodes in the integer registers (BMI1, BMI2).
    Avx2X10,
    /// x86-64 AVX2 lane pairs, 2 nodes per batch (the AVX2 kernels' 2-node tail).
    Avx2X2,
    /// x86-64 scalar with BMI1 andn and BMI2 rorx, 1 node (the AVX2 kernels' single-node tail).
    X86X1,
    /// x86-64 AVX-512VL on ymm registers, 4 nodes per batch.
    Avx512VlX4,
    /// x86-64 AVX-512 on zmm registers, 8 nodes per batch.
    Avx512X8,
    /// x86-64 AVX-512 x8 plus one node in the integer registers (BMI1, BMI2).
    Avx512X9,
    /// Avx512VlX4 with the D-form rounds (all lanes in registers): AMD cores.
    Avx512VlX4d,
    /// Avx512X8 with the D-form rounds: AMD cores (Zen 4: 1.12x, Zen 5: 1.19x).
    Avx512X8d,
    /// Avx512X9 with the D-form rounds: the pick on Zen 4 (1.17x Avx512X9).
    Avx512X9d,
    /// AArch64 Advanced SIMD, 2 nodes per batch.
    NeonX2,
    /// AArch64 FEAT_SHA3, 2 nodes per batch.
    Sha3X2,
    /// AArch64 scalar with lazy rotations, 1 node.
    ScalarX1,
    /// AArch64 SHA3 x2 interleaved with a lazy-rotation scalar node (Arm cores).
    Sha3X3,
    /// AArch64 SHA3 x2 interleaved with a ROR scalar node (Apple cores).
    Sha3X3r,
    /// AArch64 SHA3 x3 with no chi output split into BIC + EOR (Neoverse V3).
    Sha3X3u,
    /// AArch64 SHA3 x3 with every chi output split into BIC + EOR (Neoverse V2).
    Sha3X3s,
    /// AArch64 Advanced SIMD x2 interleaved with a lazy-rotation scalar node.
    NeonX3,
    /// RISC-V RV64 base scalar, 1 node.
    Rv64X1,
    /// RISC-V scalar with Zbb rotates, 1 node.
    ZbbX1,
    /// RISC-V Vector (RVV 1.0).
    Rvv,
    /// RISC-V Vector with Zvkb vector rotates.
    RvvZvkb,
}

/// Returned by [`Backend::hash`] when the kernel is not built for this
/// target or the CPU lacks its instructions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Unsupported(pub Backend);

impl fmt::Display for Unsupported {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "keccaktree backend {} is not supported on this CPU", self.0.name())
    }
}

impl Backend {
    /// Every backend, in no particular order.
    pub const ALL: [Backend; 27] = [
        Backend::Generic,
        Backend::Avx2X4,
        Backend::Avx2X8,
        Backend::Avx2X5,
        Backend::Avx2X6,
        Backend::Avx2X9,
        Backend::Avx2X10,
        Backend::Avx2X2,
        Backend::X86X1,
        Backend::Avx512VlX4,
        Backend::Avx512X8,
        Backend::Avx512X9,
        Backend::Avx512VlX4d,
        Backend::Avx512X8d,
        Backend::Avx512X9d,
        Backend::NeonX2,
        Backend::Sha3X2,
        Backend::ScalarX1,
        Backend::Sha3X3,
        Backend::Sha3X3r,
        Backend::Sha3X3u,
        Backend::Sha3X3s,
        Backend::NeonX3,
        Backend::Rv64X1,
        Backend::ZbbX1,
        Backend::Rvv,
        Backend::RvvZvkb,
    ];

    /// The kernel's name in the C library (`keccaktree_keccak256_<name>`,
    /// and `keccaktree_keccak320_<name>` for its keccak320 twin).
    pub fn name(self) -> &'static str {
        match self {
            Backend::Generic => "generic",
            Backend::Avx2X4 => "avx2_x4",
            Backend::Avx2X8 => "avx2_x8",
            Backend::Avx2X5 => "avx2_x5",
            Backend::Avx2X6 => "avx2_x6",
            Backend::Avx2X9 => "avx2_x9",
            Backend::Avx2X10 => "avx2_x10",
            Backend::Avx2X2 => "avx2_x2",
            Backend::X86X1 => "x86_x1",
            Backend::Avx512VlX4 => "avx512vl_x4",
            Backend::Avx512X8 => "avx512_x8",
            Backend::Avx512X9 => "avx512_x9",
            Backend::Avx512VlX4d => "avx512vl_x4d",
            Backend::Avx512X8d => "avx512_x8d",
            Backend::Avx512X9d => "avx512_x9d",
            Backend::NeonX2 => "neon_x2",
            Backend::Sha3X2 => "sha3_x2",
            Backend::ScalarX1 => "scalar_x1",
            Backend::Sha3X3 => "sha3_x3",
            Backend::Sha3X3r => "sha3_x3r",
            Backend::Sha3X3u => "sha3_x3u",
            Backend::Sha3X3s => "sha3_x3s",
            Backend::NeonX3 => "neon_x3",
            Backend::Rv64X1 => "rv64_x1",
            Backend::ZbbX1 => "zbb_x1",
            Backend::Rvv => "rvv",
            Backend::RvvZvkb => "rvv_zvkb",
        }
    }

    /// The C function, if the kernel is built for this target and the CPU
    /// can run it.
    pub fn function(self) -> Option<ffi::HashFn> {
        match self {
            Backend::Generic => Some(ffi::keccaktree_keccak256_generic),
            #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
            Backend::Avx2X4 if x86::avx2() && x86::bmi() => Some(ffi::keccaktree_keccak256_avx2_x4),
            #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
            Backend::Avx2X8 if x86::avx2() && x86::bmi() => Some(ffi::keccaktree_keccak256_avx2_x8),
            #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
            Backend::Avx2X5 if x86::avx2() && x86::bmi() => Some(ffi::keccaktree_keccak256_avx2_x5),
            #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
            Backend::Avx2X6 if x86::avx2() && x86::bmi() => Some(ffi::keccaktree_keccak256_avx2_x6),
            #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
            Backend::Avx2X9 if x86::avx2() && x86::bmi() => Some(ffi::keccaktree_keccak256_avx2_x9),
            #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
            Backend::Avx2X10 if x86::avx2() && x86::bmi() => Some(ffi::keccaktree_keccak256_avx2_x10),
            #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
            Backend::Avx2X2 if x86::avx2() && x86::bmi() => Some(ffi::keccaktree_keccak256_avx2_x2),
            #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
            Backend::X86X1 if x86::bmi() => Some(ffi::keccaktree_keccak256_x86_x1),
            #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
            Backend::Avx512VlX4 if x86::avx512() && x86::bmi() => Some(ffi::keccaktree_keccak256_avx512vl_x4),
            #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
            Backend::Avx512X8 if x86::avx512() && x86::bmi() => Some(ffi::keccaktree_keccak256_avx512_x8),
            #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
            Backend::Avx512X9 if x86::avx512() && x86::bmi() => Some(ffi::keccaktree_keccak256_avx512_x9),
            #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
            Backend::Avx512VlX4d if x86::avx512() && x86::bmi() => Some(ffi::keccaktree_keccak256_avx512vl_x4d),
            #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
            Backend::Avx512X8d if x86::avx512() && x86::bmi() => Some(ffi::keccaktree_keccak256_avx512_x8d),
            #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
            Backend::Avx512X9d if x86::avx512() && x86::bmi() => Some(ffi::keccaktree_keccak256_avx512_x9d),
            #[cfg(all(keccaktree_asm, target_arch = "aarch64"))]
            Backend::NeonX2 => Some(ffi::keccaktree_keccak256_neon_x2),
            #[cfg(all(keccaktree_asm, target_arch = "aarch64"))]
            Backend::ScalarX1 => Some(ffi::keccaktree_keccak256_scalar_x1),
            #[cfg(all(keccaktree_asm, target_arch = "aarch64"))]
            Backend::Sha3X2 if arm::sha3() => Some(ffi::keccaktree_keccak256_sha3_x2),
            #[cfg(all(keccaktree_asm, target_arch = "aarch64"))]
            Backend::Sha3X3 if arm::sha3() => Some(ffi::keccaktree_keccak256_sha3_x3),
            #[cfg(all(keccaktree_asm, target_arch = "aarch64"))]
            Backend::Sha3X3r if arm::sha3() => Some(ffi::keccaktree_keccak256_sha3_x3r),
            #[cfg(all(keccaktree_asm, target_arch = "aarch64"))]
            Backend::Sha3X3u if arm::sha3() => Some(ffi::keccaktree_keccak256_sha3_x3u),
            #[cfg(all(keccaktree_asm, target_arch = "aarch64"))]
            Backend::Sha3X3s if arm::sha3() => Some(ffi::keccaktree_keccak256_sha3_x3s),
            #[cfg(all(keccaktree_asm, target_arch = "aarch64"))]
            Backend::NeonX3 => Some(ffi::keccaktree_keccak256_neon_x3),
            #[cfg(all(keccaktree_asm, target_arch = "riscv64"))]
            Backend::Rv64X1 => Some(ffi::keccaktree_keccak256_rv64_x1),
            #[cfg(all(keccaktree_asm, target_arch = "riscv64"))]
            Backend::ZbbX1 if riscv::ext() & riscv::ZBB != 0 => Some(ffi::keccaktree_keccak256_zbb_x1),
            #[cfg(all(keccaktree_asm, target_arch = "riscv64"))]
            Backend::Rvv if riscv::ext() & riscv::V != 0 => Some(ffi::keccaktree_keccak256_rvv),
            #[cfg(all(keccaktree_asm, target_arch = "riscv64"))]
            Backend::RvvZvkb if riscv::ext() & (riscv::V | riscv::ZVKB) == riscv::V | riscv::ZVKB => {
                Some(ffi::keccaktree_keccak256_rvv_zvkb)
            }
            _ => None,
        }
    }

    /// The kernel's keccak320 twin (80-byte nodes, 40-byte digests), under
    /// the same conditions as [`Backend::function`].
    pub fn function320(self) -> Option<ffi::HashFn> {
        match self {
            Backend::Generic => Some(ffi::keccaktree_keccak320_generic),
            #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
            Backend::Avx2X4 if x86::avx2() && x86::bmi() => Some(ffi::keccaktree_keccak320_avx2_x4),
            #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
            Backend::Avx2X8 if x86::avx2() && x86::bmi() => Some(ffi::keccaktree_keccak320_avx2_x8),
            #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
            Backend::Avx2X5 if x86::avx2() && x86::bmi() => Some(ffi::keccaktree_keccak320_avx2_x5),
            #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
            Backend::Avx2X6 if x86::avx2() && x86::bmi() => Some(ffi::keccaktree_keccak320_avx2_x6),
            #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
            Backend::Avx2X9 if x86::avx2() && x86::bmi() => Some(ffi::keccaktree_keccak320_avx2_x9),
            #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
            Backend::Avx2X10 if x86::avx2() && x86::bmi() => Some(ffi::keccaktree_keccak320_avx2_x10),
            #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
            Backend::Avx2X2 if x86::avx2() && x86::bmi() => Some(ffi::keccaktree_keccak320_avx2_x2),
            #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
            Backend::X86X1 if x86::bmi() => Some(ffi::keccaktree_keccak320_x86_x1),
            #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
            Backend::Avx512VlX4 if x86::avx512() && x86::bmi() => Some(ffi::keccaktree_keccak320_avx512vl_x4),
            #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
            Backend::Avx512X8 if x86::avx512() && x86::bmi() => Some(ffi::keccaktree_keccak320_avx512_x8),
            #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
            Backend::Avx512X9 if x86::avx512() && x86::bmi() => Some(ffi::keccaktree_keccak320_avx512_x9),
            #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
            Backend::Avx512VlX4d if x86::avx512() && x86::bmi() => Some(ffi::keccaktree_keccak320_avx512vl_x4d),
            #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
            Backend::Avx512X8d if x86::avx512() && x86::bmi() => Some(ffi::keccaktree_keccak320_avx512_x8d),
            #[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
            Backend::Avx512X9d if x86::avx512() && x86::bmi() => Some(ffi::keccaktree_keccak320_avx512_x9d),
            #[cfg(all(keccaktree_asm, target_arch = "aarch64"))]
            Backend::NeonX2 => Some(ffi::keccaktree_keccak320_neon_x2),
            #[cfg(all(keccaktree_asm, target_arch = "aarch64"))]
            Backend::ScalarX1 => Some(ffi::keccaktree_keccak320_scalar_x1),
            #[cfg(all(keccaktree_asm, target_arch = "aarch64"))]
            Backend::Sha3X2 if arm::sha3() => Some(ffi::keccaktree_keccak320_sha3_x2),
            #[cfg(all(keccaktree_asm, target_arch = "aarch64"))]
            Backend::Sha3X3 if arm::sha3() => Some(ffi::keccaktree_keccak320_sha3_x3),
            #[cfg(all(keccaktree_asm, target_arch = "aarch64"))]
            Backend::Sha3X3r if arm::sha3() => Some(ffi::keccaktree_keccak320_sha3_x3r),
            #[cfg(all(keccaktree_asm, target_arch = "aarch64"))]
            Backend::Sha3X3u if arm::sha3() => Some(ffi::keccaktree_keccak320_sha3_x3u),
            #[cfg(all(keccaktree_asm, target_arch = "aarch64"))]
            Backend::Sha3X3s if arm::sha3() => Some(ffi::keccaktree_keccak320_sha3_x3s),
            #[cfg(all(keccaktree_asm, target_arch = "aarch64"))]
            Backend::NeonX3 => Some(ffi::keccaktree_keccak320_neon_x3),
            #[cfg(all(keccaktree_asm, target_arch = "riscv64"))]
            Backend::Rv64X1 => Some(ffi::keccaktree_keccak320_rv64_x1),
            #[cfg(all(keccaktree_asm, target_arch = "riscv64"))]
            Backend::ZbbX1 if riscv::ext() & riscv::ZBB != 0 => Some(ffi::keccaktree_keccak320_zbb_x1),
            #[cfg(all(keccaktree_asm, target_arch = "riscv64"))]
            Backend::Rvv if riscv::ext() & riscv::V != 0 => Some(ffi::keccaktree_keccak320_rvv),
            #[cfg(all(keccaktree_asm, target_arch = "riscv64"))]
            Backend::RvvZvkb if riscv::ext() & (riscv::V | riscv::ZVKB) == riscv::V | riscv::ZVKB => {
                Some(ffi::keccaktree_keccak320_rvv_zvkb)
            }
            _ => None,
        }
    }

    /// Whether [`Backend::hash`] can run this kernel here.
    pub fn is_supported(self) -> bool {
        self.function().is_some()
    }

    /// Like [`hash`], with this kernel.
    ///
    /// # Panics
    /// If `chunks` is shorter than `64 * count` or `out` shorter than `32 * count`.
    pub fn hash(self, out: &mut [u8], chunks: &[u8], count: usize) -> Result<(), Unsupported> {
        let f = self.function().ok_or(Unsupported(self))?;
        check(out.len(), chunks.len(), count);
        unsafe { f(out.as_mut_ptr(), chunks.as_ptr(), count as u64) };
        Ok(())
    }

    /// Makes [`hash`] and the C `keccaktree_hash` use this kernel from now on
    /// (process-wide). [`init`] goes back to automatic selection.
    pub fn select(self) -> Result<(), Unsupported> {
        let f = self.function().ok_or(Unsupported(self))?;
        unsafe { ffi::keccaktree_init(Some(f)) };
        Ok(())
    }

    /// Like [`hash320`], with this kernel's keccak320 twin.
    ///
    /// # Panics
    /// If `chunks` is shorter than `80 * count` or `out` shorter than `40 * count`.
    pub fn hash320(self, out: &mut [u8], chunks: &[u8], count: usize) -> Result<(), Unsupported> {
        let f = self.function320().ok_or(Unsupported(self))?;
        check320(out.len(), chunks.len(), count);
        unsafe { f(out.as_mut_ptr(), chunks.as_ptr(), count as u64) };
        Ok(())
    }

    /// Makes [`hash320`] and the C `keccaktree_hash320` use this kernel's
    /// twin from now on (process-wide). [`init320`] goes back to automatic
    /// selection. keccak256 and keccak320 are selected independently.
    pub fn select320(self) -> Result<(), Unsupported> {
        let f = self.function320().ok_or(Unsupported(self))?;
        unsafe { ffi::keccaktree_init320(Some(f)) };
        Ok(())
    }
}

impl fmt::Display for Backend {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

// Same conditions as the C dispatcher (src/keccaktree.c); the std macros
// also check that the OS saves the ymm/zmm state.
#[cfg(all(keccaktree_asm, target_arch = "x86_64"))]
mod x86 {
    pub fn avx2() -> bool {
        is_x86_feature_detected!("avx2")
    }

    pub fn avx512() -> bool {
        is_x86_feature_detected!("avx512f")
            && is_x86_feature_detected!("avx512vl")
            && is_x86_feature_detected!("avx512bw")
    }

    /// andn and rorx: x86_x1, the single-node tail of every AVX-512 and
    /// AVX2 kernel, and the scalar nodes of the hybrid kernels
    pub fn bmi() -> bool {
        is_x86_feature_detected!("bmi1") && is_x86_feature_detected!("bmi2")
    }
}

#[cfg(all(keccaktree_asm, target_arch = "aarch64"))]
mod arm {
    pub fn sha3() -> bool {
        std::arch::is_aarch64_feature_detected!("sha3")
    }
}

// riscv_hwprobe(RISCV_HWPROBE_KEY_IMA_EXT_0), as in src/keccaktree.c; std's
// is_riscv_feature_detected! is not stable for V and Zvkb yet.
#[cfg(all(keccaktree_asm, target_arch = "riscv64"))]
mod riscv {
    pub const V: u64 = 1 << 2;
    pub const ZBB: u64 = 1 << 4;
    pub const ZVKB: u64 = 1 << 19;

    #[cfg(target_os = "linux")]
    pub fn ext() -> u64 {
        const KEY_IMA_EXT_0: u64 = 4;
        let mut probe: [u64; 2] = [KEY_IMA_EXT_0, 0];
        let ret: isize;
        // riscv_hwprobe(pairs, pair_count, cpusetsize, cpus, flags), Linux 6.4+
        unsafe {
            core::arch::asm!(
                "ecall",
                inlateout("a0") probe.as_mut_ptr() as isize => ret,
                in("a1") 1usize,
                in("a2") 0usize,
                in("a3") 0usize,
                in("a4") 0usize,
                in("a7") 258usize,
                options(nostack),
            );
        }
        if ret == 0 && probe[0] == KEY_IMA_EXT_0 {
            probe[1]
        } else {
            0
        }
    }

    #[cfg(not(target_os = "linux"))]
    pub fn ext() -> u64 {
        0
    }
}
