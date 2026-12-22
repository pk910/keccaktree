/*
MIT License

Keccaktree: batched keccak256 for Merkle trees, API-compatible with hashtree,
and keccak320, the same sponge with 40-byte digests (SHAKE256 by default).
*/
#ifndef KECCAKTREE_H
#define KECCAKTREE_H

#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* Same shape as hashtree_hash_fcn: hash `count` 64-byte chunks from `input`
 * into `count` consecutive 32-byte digests in `output`.
 * digest[i] = keccak256(input[64*i .. 64*i+63])   (Ethereum keccak256, pad 0x01)
 * `output` may alias `input` (in-place layer reduction, output == input). */
typedef void (*keccaktree_hash_fcn)(unsigned char*, const unsigned char*, uint64_t);

/** Select the implementation, or auto-detect from the CPU when `NULL`.
 * Optional: auto-detection also happens on the first hash call. */
void keccaktree_init(keccaktree_hash_fcn override);

/** The kernel auto-detection picks, without installing it. It only reads
 * what the CPU reports (feature bits, vendor, family, core type: a few
 * CPUID reads or one getauxval / sysctl / riscv_hwprobe call); nothing is
 * run or timed, so it is cheap and returns the same kernel on every call
 * and in every process on a machine. */
keccaktree_hash_fcn keccaktree_detect(void);

void keccaktree_hash(unsigned char* output, const unsigned char* input, uint64_t count);

/* Portable C, one node at a time. Works on every platform and endianness. */
void keccaktree_keccak256_generic(unsigned char* output, const unsigned char* input, uint64_t count);

#ifdef __x86_64__
/* Undefined behavior if called without appropriate hardware support */
void keccaktree_keccak256_avx2_x4(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak256_avx2_x8(unsigned char* output, const unsigned char* input, uint64_t count);
/* 2 nodes at a time (lane pairs); avx2_x10 hands calls of 2 nodes to it */
void keccaktree_keccak256_avx2_x2(unsigned char* output, const unsigned char* input, uint64_t count);
/* avx2_x8 interleaved with one or two nodes in the general registers, and
 * avx2_x4 with one or two (AVX2 + BMI1 + BMI2) */
void keccaktree_keccak256_avx2_x9(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak256_avx2_x10(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak256_avx2_x5(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak256_avx2_x6(unsigned char* output, const unsigned char* input, uint64_t count);
/* the AVX-512 kernels need AVX-512F, VL and BW, and BMI1 + BMI2 */
void keccaktree_keccak256_avx512vl_x4(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak256_avx512_x8(unsigned char* output, const unsigned char* input, uint64_t count);
/* avx512_x8 interleaved with one node in the general registers (AVX-512F
 * + VL + BW + BMI1 + BMI2): cores whose 512-bit units leave the integer side
 * and the dispatch width idle (Zen 4) */
void keccaktree_keccak256_avx512_x9(unsigned char* output, const unsigned char* input, uint64_t count);
/* the same three with the D-form rounds (all 25 lanes in registers, 35
 * instead of 60 vpternlogq per round): faster on AMD (Zen 4 avx512_x9d
 * 1.17x avx512_x9, Zen 5 avx512_x8d 1.19x avx512_x8), slower on Ice Lake;
 * keccaktree_detect picks them by vendor, family and AVX512-FP16 */
void keccaktree_keccak256_avx512vl_x4d(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak256_avx512_x8d(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak256_avx512_x9d(unsigned char* output, const unsigned char* input, uint64_t count);
/* per-core dispatch for CPUs with two kinds of cores (CPUID hybrid flag;
 * needs RDPID): avx2_x8 on the P-cores, avx2_x6 on the E-cores, looked up
 * on every call from the logical CPU the call runs on */
void keccaktree_keccak256_avx2_hybrid(unsigned char* output, const unsigned char* input, uint64_t count);
/* one node at a time in the general registers (BMI1 + BMI2); the AVX2
 * kernels hand their single remaining node to it */
void keccaktree_keccak256_x86_x1(unsigned char* output, const unsigned char* input, uint64_t count);
#endif

#ifdef __aarch64__
void keccaktree_keccak256_neon_x2(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak256_sha3_x2(unsigned char* output, const unsigned char* input, uint64_t count);
/* lazy-rotation scalar, and sha3_x2 interleaved with it (cores that run a
 * shifted-operand EOR/BIC at full rate) */
void keccaktree_keccak256_scalar_x1(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak256_sha3_x3(unsigned char* output, const unsigned char* input, uint64_t count);
/* neon_x2 interleaved with the lazy-rotation scalar node (cores without
 * FEAT_SHA3 whose integer side has room beside the vector side) */
void keccaktree_keccak256_neon_x3(unsigned char* output, const unsigned char* input, uint64_t count);
/* sha3_x2 interleaved with a plain-rotation scalar node (cores where a
 * shifted operand costs extra) */
void keccaktree_keccak256_sha3_x3r(unsigned char* output, const unsigned char* input, uint64_t count);
/* sha3_x3 with no chi output split into BIC + EOR (cores with more than
 * one vector pipe for SHA3 instructions: Neoverse V3), and with all of
 * them split (one such pipe out of four: Neoverse V2) */
void keccaktree_keccak256_sha3_x3u(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak256_sha3_x3s(unsigned char* output, const unsigned char* input, uint64_t count);

#endif

#if defined(__riscv) && __riscv_xlen == 64
/* one node at a time in the general registers: base RV64I, and with Zbb */
void keccaktree_keccak256_rv64_x1(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak256_zbb_x1(unsigned char* output, const unsigned char* input, uint64_t count);
/* VLEN/64 nodes at a time with RVV 1.0, and with RVV 1.0 + Zvkb */
void keccaktree_keccak256_rvv(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak256_rvv_zvkb(unsigned char* output, const unsigned char* input, uint64_t count);
#endif

/*
 * keccak320: the same construction with 40-byte digests. Hashes `count`
 * 80-byte chunks (two 40-byte children) from `input` into `count`
 * consecutive 40-byte digests in `output`:
 * digest[i] = keccak320(input[80*i .. 80*i+79])
 * keccak320(x) is the first 40 bytes the Keccak sponge squeezes for x. As
 * built by default that is SHAKE256(x) with 40 bytes of output (FIPS 202):
 * the domain byte 0x1f after the data and a rate of 136 bytes. Both are
 * fixed when the library is built (keccak_variant.h):
 *   KT320_DS    the domain byte: 0x1f SHAKE, 0x01 the padding of keccak256
 *               (at rate 136 the first 32 bytes are then keccak256(x)),
 *               0x06 SHA-3
 *   KT320_RATE  136 bytes (capacity 512, SHAKE256 and keccak256) or 120
 *               bytes (capacity 640, twice the digest size)
 * keccaktree_keccak320_domain() and keccaktree_keccak320_rate() return the
 * ones built in. `output` may alias `input`, as for keccak256.
 *
 * Every keccak256 kernel has a keccak320 twin, assembled from the same
 * source and selected by the same rules; the functions below mirror the
 * keccak256 ones. The two hashes are selected independently.
 */
void keccaktree_init320(keccaktree_hash_fcn override);
keccaktree_hash_fcn keccaktree_detect320(void);
void keccaktree_hash320(unsigned char* output, const unsigned char* input, uint64_t count);
unsigned keccaktree_keccak320_rate(void);
unsigned keccaktree_keccak320_domain(void);

void keccaktree_keccak320_generic(unsigned char* output, const unsigned char* input, uint64_t count);
#ifdef __x86_64__
/* Undefined behavior if called without appropriate hardware support */
void keccaktree_keccak320_avx2_x4(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak320_avx2_x8(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak320_avx2_x2(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak320_avx2_x9(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak320_avx2_x10(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak320_avx2_x5(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak320_avx2_x6(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak320_avx512vl_x4(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak320_avx512_x8(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak320_avx512_x9(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak320_avx512vl_x4d(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak320_avx512_x8d(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak320_avx512_x9d(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak320_avx2_hybrid(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak320_x86_x1(unsigned char* output, const unsigned char* input, uint64_t count);
#endif
#ifdef __aarch64__
void keccaktree_keccak320_neon_x2(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak320_sha3_x2(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak320_scalar_x1(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak320_sha3_x3(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak320_neon_x3(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak320_sha3_x3r(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak320_sha3_x3u(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak320_sha3_x3s(unsigned char* output, const unsigned char* input, uint64_t count);
#endif
#if defined(__riscv) && __riscv_xlen == 64
void keccaktree_keccak320_rv64_x1(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak320_zbb_x1(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak320_rvv(unsigned char* output, const unsigned char* input, uint64_t count);
void keccaktree_keccak320_rvv_zvkb(unsigned char* output, const unsigned char* input, uint64_t count);
#endif

#ifdef KECCAKTREE_HASHTREE_COMPAT
/* Source-level drop-in: code written against hashtree.h compiles unchanged. */
#define hashtree_hash_fcn keccaktree_hash_fcn
#define hashtree_init keccaktree_init
#define hashtree_hash keccaktree_hash
#endif

#ifdef __cplusplus
}
#endif
#endif
