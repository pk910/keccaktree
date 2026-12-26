/* Runtime dispatch, same contract as hashtree.c */
#include "keccaktree.h"
#include "keccak_variant.h"

#ifdef __x86_64__
#include <cpuid.h>
#endif
#if defined(__aarch64__) && defined(__linux__)
#include <asm/hwcap.h>
#include <sys/auxv.h>
#endif
#if defined(__aarch64__) && defined(__APPLE__)
/* declared here, not through <sys/sysctl.h>: the library then needs no
 * macOS SDK to compile, only a compiler that targets arm64-apple-macos */
#include <stddef.h>
int sysctlbyname(const char*, void*, size_t*, void*, size_t);
#endif

/* Kernel selection reads what the CPU reports about itself and nothing
 * else: no kernel is run or timed to choose one, so the first hash call
 * costs a handful of CPUID reads (x86-64), one getauxval and one emulated
 * MIDR_EL1 read (Linux/AArch64), two sysctls (macOS) or one riscv_hwprobe
 * call (Linux/RISC-V), and every process on a machine picks the same
 * kernel whatever core it happens to start on.
 *
 * The instruction set extensions decide what can run (CPUID feature bits
 * plus the OS register state from XGETBV, AT_HWCAP, hw.optional,
 * riscv_hwprobe and vlenb). Where several kernels can run and differ only
 * in how they suit the core, a short table of the cores they were measured
 * on decides (vendor, family, core type, MIDR implementer and part); an
 * unknown core gets the kernel with the smallest loss on the measured
 * ones. The Go bindings apply the same rules to the same inputs
 * (bindings_*.go); a change here needs the same change there.
 *
 * An earlier version timed the candidates once per process instead. That
 * took 0.25 to 0.5 ms at the first call, and on CPUs with two kinds of
 * cores it measured whichever core the first call ran on: on a Core
 * i9-14900K 87% of the processes started on an E-core and kept avx2_x6
 * for good, which runs 54% slower than avx2_x8 on the P-cores. */

#if defined(__riscv) && __riscv_xlen == 64
#ifdef __linux__
#include <sys/syscall.h>
#include <unistd.h>
#ifndef __NR_riscv_hwprobe
#define __NR_riscv_hwprobe 258 /* Linux 6.4+ */
#endif
#endif
/* riscv_hwprobe key and bits (asm/hwprobe.h, defined here for older headers) */
struct keccaktree_hwprobe { int64_t key; uint64_t value; };
#define KT_HWPROBE_KEY_IMA_EXT_0 4
#define KT_HWPROBE_IMA_V         (1ULL << 2)
#define KT_HWPROBE_EXT_ZBB       (1ULL << 4)
#define KT_HWPROBE_EXT_ZVKB      (1ULL << 19)
#endif

static void init_and_hash(unsigned char* output, const unsigned char* input, uint64_t count);
static keccaktree_hash_fcn hash_ptr = init_and_hash;

#if defined(__aarch64__) && defined(__APPLE__)
static int keccaktree_sysctl_flag(const char* name) {
    int v = 0;
    size_t len = sizeof(v);
    return sysctlbyname(name, &v, &len, NULL, 0) == 0 && v != 0;
}
#endif

#ifdef __x86_64__
static uint64_t xgetbv0(void) {
    uint32_t lo, hi;
    __asm__ volatile("xgetbv" : "=a"(lo), "=d"(hi) : "c"(0));
    return ((uint64_t)hi << 32) | lo;
}
#endif

#if defined(__riscv) && __riscv_xlen == 64
static uint64_t keccaktree_riscv_vlenb(void) {
    uint64_t vlenb;
    __asm__ volatile(".option push\n.option arch, +v\ncsrr %0, vlenb\n.option pop" : "=r"(vlenb));
    return vlenb;
}
#endif

#ifdef __x86_64__
/* x86-64. Every assembly kernel needs BMI1 and BMI2 (the scalar kernel
 * x86_x1 and the scalar nodes of the hybrids use andn and rorx, and every
 * vector kernel hands its last node to x86_x1); a hypervisor can hide them
 * from a CPU that has AVX2, and then the portable C runs.
 *
 * AVX-512 (F + VL + BW: the rotations by 8 and 56 are EVEX vpshufb; zmm
 * state enabled), ns per node at 1024 nodes:
 *   AMD family 19h (Zen 4)          avx512_x9d    43.3 (EPYC 9R14, 9V74),
 *                                   x8d 47.8, x8 53.7: the double-pumped
 *                                   512-bit units leave the integer ALUs
 *                                   and the dispatch width to a scalar node
 *   Intel Cannon/Ice/Tiger/Rocket   avx512vl_x4   one 512-bit ALU port, but
 *   Lake client                                   three for 256-bit ops
 *   every other Intel               avx512_x8     below
 *   everything else (Zen 5)         avx512_x8d    20.8 (EPYC 9R45, 9V45),
 *                                   x8 24.8, x9d 24.1: 35 instead of 60
 *                                   vpternlogq per round
 * avx512_x8 against avx512_x8d on Intel, which has two 512-bit ALU ports
 * and counts the five ALU ops x8d adds per round:
 *   Ice Lake (8370C)                x8d 0.935x
 *   Sapphire Rapids (8488C, AWS)    37.3 / 39.2   x8d 0.95x
 *   Emerald Rapids (8559C, AWS)     34.6 / 36.4   x8d 0.95x
 *   Granite Rapids (6975P-C, AWS)   35.9 / 37.5   x8d 0.96x
 *   Emerald Rapids (8573C, Azure)   44.8 or 50.7 / 47.1..49.0
 *   Granite Rapids (6973P-C, Azure) 35.7 / 35.1   x8d 1.02x
 * Under Hyper-V avx512_x8, which keeps five lanes in memory, runs in one
 * of two states on the same model (one VM held 50.7, another moved
 * between the two; neither the stack nor the buffer offsets select it),
 * and avx512_x8d, all in registers, does not. x8 is at most 4% behind
 * there and 4..5% ahead everywhere else, so every Intel server core gets
 * it. avx512_x9d is 0.86x avx512_x8d on Zen 5 and 0.6..0.9x on Intel, so
 * it is only picked where it was measured to win.
 *
 * AVX2, ns per node at 1024 nodes (best kernel first):
 *   Zen 1 (EPYC 7571)   x5 346, x4 360, x10 385, x8 392, x9 394
 *   Zen 2 (EPYC 7R32)   x5 116, x10 124, x9 125, x4 136, x8 140
 *   Zen 3 (EPYC 7R13)   x9 82, x8 85, x4 89, x5 93, x10 98
 *   Zen 5 (EPYC 9R45)   x10 54, x9 60, x5 61, x8 66
 *   Raptor Cove (P)     x8 69, x4 71, x5 77, x10 83, x6 106
 *   Gracemont (E)       x6 136, x5 137, x10 142, x4 178, x8 179
 * Zen 3 is the same on every host measured (EPYC 7763 on Azure: x9 91, x8
 * 94, x10 109; EPYC-Milan on Hetzner: 79, 83, 106), and so is Zen 4 where
 * the hypervisor hides AVX-512 (Azure Dasv5 on EPYC 9V74: 102, 107, 138);
 * with both threads of a core hashing, x9 and x8 tie on Zen 3 and x5
 * stays ahead on Zen 1 and Zen 2. Zen 5 only gets here with AVX-512
 * hidden. So: AMD family 19h avx2_x9, later families avx2_x10; Intel
 * avx2_x8, or avx2_x6 where CPUID leaf 1AH reports an Atom core (Alder
 * Lake-N, Sierra Forest); CPUs with both kinds of cores the per-core
 * dispatcher avx2_hybrid, which picks between those two on every call;
 * everything else (Zen 1, Zen 2, Hygon, other vendors) avx2_x5, at most
 * 14% behind the best kernel on each of the others. */
static void keccaktree_cpuid(uint32_t leaf, uint32_t sub, uint32_t r[4]) {
    r[0] = r[1] = r[2] = r[3] = 0;
    __get_cpuid_count(leaf, sub, &r[0], &r[1], &r[2], &r[3]);
}

keccaktree_hash_fcn keccaktree_detect(void) {
    uint32_t r[4];
    keccaktree_cpuid(0, 0, r);
    uint32_t max_leaf = r[0];
    int intel = r[1] == 0x756e6547 && r[3] == 0x49656e69 && r[2] == 0x6c65746e; /* GenuineIntel */
    int amd = (r[1] == 0x68747541 && r[3] == 0x69746e65 && r[2] == 0x444d4163) || /* AuthenticAMD */
              (r[1] == 0x6f677948 && r[3] == 0x6e65476e && r[2] == 0x656e6975);   /* HygonGenuine */
    keccaktree_cpuid(1, 0, r);
    if (max_leaf < 7 || !(r[2] & bit_OSXSAVE)) return &keccaktree_keccak256_generic;
    uint32_t family = (r[0] >> 8) & 0xf, model = (r[0] >> 4) & 0xf;
    if (family == 0xf) family += (r[0] >> 20) & 0xff;
    if (family >= 6) model |= ((r[0] >> 16) & 0xf) << 4;
    uint64_t xcr0 = xgetbv0();
    int os_ymm = (xcr0 & 0x6) == 0x6;
    int os_zmm = (xcr0 & 0xe6) == 0xe6;
    keccaktree_cpuid(7, 0, r);
    if (!(r[1] & bit_BMI) || !(r[1] & bit_BMI2)) return &keccaktree_keccak256_generic;
    if (os_zmm && (r[1] & bit_AVX512F) && (r[1] & bit_AVX512VL) && (r[1] & bit_AVX512BW)) {
        if (amd && family == 0x19) return &keccaktree_keccak256_avx512_x9d;
        if (intel && family == 6 &&
            (model == 0x66 || model == 0x7d || model == 0x7e || model == 0x8c || model == 0x8d || model == 0xa7))
            return &keccaktree_keccak256_avx512vl_x4;
        if (intel) return &keccaktree_keccak256_avx512_x8;
        return &keccaktree_keccak256_avx512_x8d;
    }
    if (os_ymm && (r[1] & bit_AVX2)) {
        int hybrid = (r[3] >> 15) & 1, rdpid = (r[2] >> 22) & 1;
        if (hybrid && rdpid && max_leaf >= 0x1a) return &keccaktree_keccak256_avx2_hybrid;
        if (amd && family == 0x19) return &keccaktree_keccak256_avx2_x9;
        if (amd && family > 0x19) return &keccaktree_keccak256_avx2_x10;
        if (intel && !hybrid) {
            if (max_leaf >= 0x1a) {
                keccaktree_cpuid(0x1a, 0, r);
                if ((r[0] >> 24) == 0x20) return &keccaktree_keccak256_avx2_x6;
            }
            return &keccaktree_keccak256_avx2_x8;
        }
        return &keccaktree_keccak256_avx2_x5;
    }
    return &keccaktree_keccak256_x86_x1;
}
#elif defined(__aarch64__)
/* AArch64. Advanced SIMD is part of the base architecture; FEAT_SHA3
 * (EOR3, RAX1, XAR, BCAX) selects the sha3 kernels. Which of them, and
 * which kernel without FEAT_SHA3, depends on how the core runs an EOR/BIC
 * with a rotated operand, which the lazy-rotation scalar node of sha3_x3,
 * neon_x3 and scalar_x1 relies on:
 *   Neoverse V3 and the cores of    sha3_x3u   SHA3 instructions on more
 *   its design (41H; parts D84H,               than one vector pipe: no chi
 *   D83H V3AE, D82H Cortex-X4,                 output split (Graviton5: 51
 *   D85H Cortex-X925)                          ns per node, sha3_x3 63,
 *                                              sha3_x3r 58; Cobalt 200: 82,
 *                                              106, 86)
 *   Neoverse V2 and Cortex-X3       sha3_x3s   one SHA3 pipe out of four:
 *   (41H; parts D4FH, D4EH)                    every chi output split
 *                                              (Graviton4: 116, sha3_x3 124)
 *   other Arm Ltd cores with        sha3_x3    full rate (Neoverse N2: 122
 *   FEAT_SHA3 (implementer 41H)                ns per node, sha3_x2 178;
 *                                              Neoverse V1: 148, sha3_x3s
 *                                              149, sha3_x3r 194)
 *   Apple cores (61H, and macOS)    sha3_x3r   a rotated operand costs
 *                                              extra: explicit rotations
 *                                              (M1: 66, sha3_x2 77)
 *   other cores with FEAT_SHA3      sha3_x2
 *   Neoverse N1 and Cortex-A76      neon_x3    233 against 276 (scalar_x1)
 *   (the same core; 41H, parts                 and 340 (neon_x2) on N1
 *   D0CH and D0BH)
 *   everything else                 neon_x2    older cores (A72, A57) run
 *                                              the rotated form on one pipe
 * A rule covers the cores built from the design that was measured: the
 * Neoverse parts are the server builds of a Cortex-X core of the same
 * year, with the same pipes. Only the Neoverse ones were measured.
 * Linux emulates MIDR_EL1 reads from user space when it reports
 * HWCAP_CPUID; without it the implementer is unknown. */
keccaktree_hash_fcn keccaktree_detect(void) {
#if defined(__APPLE__)
    if (keccaktree_sysctl_flag("hw.optional.arm.FEAT_SHA3") || keccaktree_sysctl_flag("hw.optional.armv8_2_sha3"))
        return &keccaktree_keccak256_sha3_x3r;
    return &keccaktree_keccak256_neon_x2;
#elif defined(__linux__)
    unsigned long hwcaps = getauxval(AT_HWCAP);
    unsigned implementer = 0, part = 0;
#ifdef HWCAP_CPUID
    if (hwcaps & HWCAP_CPUID) {
        uint64_t midr;
        __asm__("mrs %0, MIDR_EL1" : "=r"(midr));
        implementer = (unsigned)(midr >> 24) & 0xff;
        part = (unsigned)(midr >> 4) & 0xfff;
    }
#endif
#ifdef HWCAP_SHA3
    if (hwcaps & HWCAP_SHA3) {
        if (implementer == 0x41) {
            if (part == 0xd84 || part == 0xd83 || part == 0xd82 || part == 0xd85) return &keccaktree_keccak256_sha3_x3u;
            if (part == 0xd4f || part == 0xd4e) return &keccaktree_keccak256_sha3_x3s;
            return &keccaktree_keccak256_sha3_x3;
        }
        return implementer == 0x61 ? &keccaktree_keccak256_sha3_x3r : &keccaktree_keccak256_sha3_x2;
    }
#endif
    if (implementer == 0x41 && (part == 0xd0c || part == 0xd0b)) return &keccaktree_keccak256_neon_x3;
    return &keccaktree_keccak256_neon_x2;
#else
    return &keccaktree_keccak256_generic;
#endif
}
#elif defined(__riscv) && __riscv_xlen == 64
/* RISC-V. Not measured on hardware, chosen by instruction counts: per
 * batch and round rvv_zvkb issues 131 vector instructions and rvv 214,
 * while one node costs zbb_x1 145 and rv64_x1 228 scalar ones. With Zvkb
 * the vector kernel wins at any VLEN; without it only from VLEN = 256 (4
 * nodes per batch) on, as at VLEN = 128 its 107 instructions per node are
 * no better than a dual-issue scalar core running zbb_x1. */
static keccaktree_hash_fcn keccaktree_riscv_select(uint64_t ext, uint64_t vlenb) {
    int v = (ext & KT_HWPROBE_IMA_V) && vlenb >= 16;
    if (v && (ext & KT_HWPROBE_EXT_ZVKB)) return &keccaktree_keccak256_rvv_zvkb;
    if (v && vlenb >= 32) return &keccaktree_keccak256_rvv;
    if (ext & KT_HWPROBE_EXT_ZBB) return &keccaktree_keccak256_zbb_x1;
    if (v) return &keccaktree_keccak256_rvv;
    return &keccaktree_keccak256_rv64_x1;
}

keccaktree_hash_fcn keccaktree_detect(void) {
    uint64_t ext = 0;
#ifdef __linux__
    struct keccaktree_hwprobe probe = {KT_HWPROBE_KEY_IMA_EXT_0, 0};
    if (syscall(__NR_riscv_hwprobe, &probe, 1, 0, NULL, 0) == 0 && probe.key == KT_HWPROBE_KEY_IMA_EXT_0)
        ext = probe.value;
#endif
    /* V in IMA_EXT_0 means the kernel has enabled it, so vlenb is readable */
    return keccaktree_riscv_select(ext, (ext & KT_HWPROBE_IMA_V) ? keccaktree_riscv_vlenb() : 0);
}
#else
keccaktree_hash_fcn keccaktree_detect(void) {
    return &keccaktree_keccak256_generic;
}
#endif

void keccaktree_init(keccaktree_hash_fcn override) {
    hash_ptr = override ? override : keccaktree_detect();
}

void keccaktree_hash(unsigned char* output, const unsigned char* input, uint64_t count) {
    (*hash_ptr)(output, input, count);
}

static void init_and_hash(unsigned char* output, const unsigned char* input, uint64_t count) {
    hash_ptr = keccaktree_detect();
    keccaktree_hash(output, input, count);
}

/* keccak320: every kernel has a twin built from the same source, and the
 * twin of the kernel keccaktree_detect picks is selected. The rules were
 * measured with keccak256; the two differ in the load, the store and
 * round 0, not in the 23 rounds that take the time. */
static void init_and_hash320(unsigned char* output, const unsigned char* input, uint64_t count);
static keccaktree_hash_fcn hash320_ptr = init_and_hash320;

keccaktree_hash_fcn keccaktree_detect320(void) {
    keccaktree_hash_fcn f = keccaktree_detect();
#define KT_TWIN(k) \
    if (f == &keccaktree_keccak256_##k) return &keccaktree_keccak320_##k;
#ifdef __x86_64__
    KT_TWIN(avx2_x4)
    KT_TWIN(avx2_x8)
    KT_TWIN(avx2_x2)
    KT_TWIN(avx2_x9)
    KT_TWIN(avx2_x10)
    KT_TWIN(avx2_x5)
    KT_TWIN(avx2_x6)
    KT_TWIN(avx512vl_x4)
    KT_TWIN(avx512_x8)
    KT_TWIN(avx512_x9)
    KT_TWIN(avx512vl_x4d)
    KT_TWIN(avx512_x8d)
    KT_TWIN(avx512_x9d)
    KT_TWIN(avx2_hybrid)
    KT_TWIN(x86_x1)
#elif defined(__aarch64__)
    KT_TWIN(neon_x2)
    KT_TWIN(sha3_x2)
    KT_TWIN(scalar_x1)
    KT_TWIN(sha3_x3)
    KT_TWIN(neon_x3)
    KT_TWIN(sha3_x3r)
    KT_TWIN(sha3_x3u)
    KT_TWIN(sha3_x3s)
#elif defined(__riscv) && __riscv_xlen == 64
    KT_TWIN(rv64_x1)
    KT_TWIN(zbb_x1)
    KT_TWIN(rvv)
    KT_TWIN(rvv_zvkb)
#endif
#undef KT_TWIN
    (void)f;
    return &keccaktree_keccak320_generic;
}

void keccaktree_init320(keccaktree_hash_fcn override) {
    hash320_ptr = override ? override : keccaktree_detect320();
}

void keccaktree_hash320(unsigned char* output, const unsigned char* input, uint64_t count) {
    (*hash320_ptr)(output, input, count);
}

static void init_and_hash320(unsigned char* output, const unsigned char* input, uint64_t count) {
    hash320_ptr = keccaktree_detect320();
    keccaktree_hash320(output, input, count);
}

unsigned keccaktree_keccak320_rate(void) {
    return KT320_RATE;
}

unsigned keccaktree_keccak320_domain(void) {
    return KT320_DS;
}
