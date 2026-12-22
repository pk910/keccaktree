/* Tests: reference sponge validated against published vectors, then every
 * backend of both hashes vs the reference for all counts 0..300, in-place,
 * and tails. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef __x86_64__
#include <cpuid.h>
#endif
#include "keccaktree.h"

static const uint64_t RC[24] = {
    0x0000000000000001ULL, 0x0000000000008082ULL, 0x800000000000808aULL, 0x8000000080008000ULL,
    0x000000000000808bULL, 0x0000000080000001ULL, 0x8000000080008081ULL, 0x8000000000008009ULL,
    0x000000000000008aULL, 0x0000000000000088ULL, 0x0000000080008009ULL, 0x000000008000000aULL,
    0x000000008000808bULL, 0x800000000000008bULL, 0x8000000000008089ULL, 0x8000000000008003ULL,
    0x8000000000008002ULL, 0x8000000000000080ULL, 0x000000000000800aULL, 0x800000008000000aULL,
    0x8000000080008081ULL, 0x8000000000008080ULL, 0x0000000080000001ULL, 0x8000000080008008ULL,
};
static const int RHO[25] = {0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39,
                            41, 45, 15, 21, 8, 18, 2, 61, 56, 14};

/* Textbook Keccak-f[1600], written independently of the generator. */
static void keccakf(uint64_t s[25]) {
    for (int r = 0; r < 24; r++) {
        uint64_t C[5], D[5], B[25];
        for (int x = 0; x < 5; x++) C[x] = s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20];
        for (int x = 0; x < 5; x++) D[x] = C[(x + 4) % 5] ^ ((C[(x + 1) % 5] << 1) | (C[(x + 1) % 5] >> 63));
        for (int i = 0; i < 25; i++) s[i] ^= D[i % 5];
        for (int x = 0; x < 5; x++)
            for (int y = 0; y < 5; y++) {
                uint64_t v = s[x + 5 * y];
                int n = RHO[x + 5 * y];
                B[y + 5 * ((2 * x + 3 * y) % 5)] = n ? (v << n) | (v >> (64 - n)) : v;
            }
        for (int x = 0; x < 5; x++)
            for (int y = 0; y < 5; y++)
                s[x + 5 * y] = B[x + 5 * y] ^ (~B[(x + 1) % 5 + 5 * y] & B[(x + 2) % 5 + 5 * y]);
        s[0] ^= RC[r];
    }
}

/* Generic sponge, any rate (multiple of 8, in bytes), any length, outlen
 * bytes out (at most the rate); pad = 0x01 keccak, 0x06 SHA-3, 0x1f SHAKE */
static void sponge(unsigned char* out, size_t outlen, const unsigned char* in, size_t len, unsigned char pad,
                   size_t rate) {
    uint64_t s[25] = {0};
    unsigned char blk[200];
    for (;;) {
        size_t n = len < rate ? len : rate;
        memset(blk, 0, rate);
        memcpy(blk, in, n);
        if (n < rate) {
            blk[n] ^= pad;
            blk[rate - 1] ^= 0x80;
        }
        for (size_t i = 0; i < rate / 8; i++) {
            uint64_t w = 0;
            for (int j = 0; j < 8; j++) w |= (uint64_t)blk[8 * i + j] << (8 * j);
            s[i] ^= w;
        }
        keccakf(s);
        if (n < rate) break;
        in += rate;
        len -= rate; /* an exact multiple ends with a padding-only block */
    }
    for (size_t i = 0; i < outlen; i++) out[i] = (unsigned char)(s[i / 8] >> (8 * (i % 8)));
}
static void sponge256(unsigned char out[32], const unsigned char* in, size_t len, unsigned char pad) {
    sponge(out, 32, in, len, pad, 136);
}

static int fails = 0;
static void hex(char* dst, const unsigned char* p, int n) {
    for (int i = 0; i < n; i++) sprintf(dst + 2 * i, "%02x", p[i]);
}
static void check_hexn(const char* name, const unsigned char* got, int n, const char* want) {
    char h[129];
    hex(h, got, n);
    int ok = strcmp(h, want) == 0;
    printf("  %-48s [ %s ]\n", name, ok ? "OK" : "FAIL");
    if (!ok) {
        printf("    got  %s\n    want %s\n", h, want);
        fails++;
    }
}
static void check_hex(const char* name, const unsigned char* got, const char* want) {
    check_hexn(name, got, 32, want);
}

static void test_reference(void) {
    unsigned char d[64];
    printf("reference sponge (published vectors)\n");
    sponge256(d, (const unsigned char*)"", 0, 0x01);
    check_hex("keccak256(\"\")", d, "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470");
    sponge256(d, (const unsigned char*)"abc", 3, 0x01);
    check_hex("keccak256(\"abc\")", d, "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45");
    sponge256(d, (const unsigned char*)"", 0, 0x06);
    check_hex("sha3-256(\"\")", d, "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a");
    sponge256(d, (const unsigned char*)"abc", 3, 0x06);
    check_hex("sha3-256(\"abc\")", d, "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532");
    unsigned char z[80] = {0};
    sponge256(d, z, 64, 0x01);
    /* keccak256(bytes32(0) ++ bytes32(0)) - the depth-1 zero hash of Ethereum keccak Merkle trees */
    check_hex("keccak256(0^64)", d, "ad3228b676f7d3cd4284a5443f17f1962b36e491b30a40b2405849e597ba5fb5");
    /* the parts keccak320 adds: more than 32 bytes out (SHAKE256, rate 136)
     * and another rate (SHA3-384, rate 104) */
    sponge(d, 40, (const unsigned char*)"abc", 3, 0x1f, 136);
    check_hexn("shake256(\"abc\", 40 bytes)", d, 40,
               "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739d5a15bef186a5386");
    sponge(d, 48, (const unsigned char*)"", 0, 0x06, 104);
    check_hexn("sha3-384(\"\")", d, 48,
               "0c63a75b845e4f7d01107d852e4c2485c51a50aaaa94fc61995e71bbee983a2a"
               "c3713831264adb47fb6bd1e058d5f004");
    /* keccak320 with the domain byte and the rate the library was built
     * with. 0x1f at rate 136 is SHAKE256 with 40 bytes out (the vectors are
     * those of Python's hashlib.shake_256); the other combinations have no
     * published vectors, theirs come from an independent implementation
     * (Python) of the sponge. */
    static const struct {
        unsigned domain, rate;
        const char *zero, *seq;
    } v320[] = {
        {0x1f, 136, "e23705e003f45d695b63c3e87ab8fdc8226b493e61c42df923cc0f03b553aaafeb3e73f6eebbc399",
         "c2a11a26513bc86d6251bb14da1e7dd654e1072daa0bc8f06eadc4e6bf0d5a50ca54790545b0f2f9"},
        {0x1f, 120, "a08406f30215e726cc297fb4daeef2651d050e8aeacdcb759ed2f7475bbf9b61e353aee5d1375d39",
         "6a3765e9e2eb2f95e8f8af45b7e748462fc1e985a285b24e874521b46bcfcb62506e98eab4076f9b"},
        {0x01, 136, "3a709301f7eafe917c7a06e209b077a9f3942799fb24b913407674a4c148589306c324ceb1e04988",
         "f0fe5c66fa31e6089ce5553a1bee59a71251a9801e1cbcd133353ce8079e085fc7f316c045df4e02"},
        {0x01, 120, "7c3ac5178c263028cfb80e9bbe4985c1f5add16fa1d5521ea73c73d5b75c701ae65009e5e1e077e9",
         "a6a2e13d3c03e00da3acfbc7471d39fe4d1d19f5067186cb16ad7a92305275e93e11714ee5772e67"},
        {0x06, 136, "c5fa98aca9ec66e1373a5a65d6d9d143b9b77465402fc4cf1bad038d0ca3f5fe6623a277f4448e58",
         "0e34ae32d043275b50e9a9e0dd024ab024213f096ca6e5b7f16b524f0b37c271df14ab87f71520e0"},
        {0x06, 120, "5bdf6f585b4c6cb06f62397a8ac8930dc64ddc26e2021c460b96699706fe91d2d164ec24d5559b2f",
         "4f88811b41f2513ea7d1f4cd09e23654488b6d2b605687fde834c572abe11cd69625e9307398c490"},
    };
    unsigned rate = keccaktree_keccak320_rate(), domain = keccaktree_keccak320_domain();
    unsigned char seq[80];
    for (int i = 0; i < 80; i++) seq[i] = (unsigned char)i;
    int known = 0;
    for (size_t i = 0; i < sizeof v320 / sizeof v320[0]; i++) {
        if (v320[i].domain != domain || v320[i].rate != rate) continue;
        known = 1;
        sponge(d, 40, z, 80, (unsigned char)domain, rate);
        check_hexn("keccak320(0^80)", d, 40, v320[i].zero);
        sponge(d, 40, seq, 80, (unsigned char)domain, rate);
        check_hexn("keccak320(00 01 .. 4f)", d, 40, v320[i].seq);
    }
    if (!known) {
        printf("  [FAIL] no keccak320 vectors for domain 0x%02x, rate %u\n", domain, rate);
        fails++;
    }
}

static uint64_t rng = 0x9E3779B97F4A7C15ULL;
static uint64_t next(void) {
    rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17;
    return rng;
}

#define MAXN 300
/* one backend of either hash: ni bytes per node, no bytes per digest */
static void test_backend_n(const char* name, keccaktree_hash_fcn f, size_t ni, size_t no) {
    static unsigned char in[MAXN * 80 + 64], out[MAXN * 40 + 64], ref[MAXN * 40], ip[MAXN * 80 + 64];
    unsigned rate = ni == 80 ? keccaktree_keccak320_rate() : 136;
    for (size_t i = 0; i < sizeof in; i++) in[i] = (unsigned char)next();
    unsigned char pad = ni == 80 ? (unsigned char)keccaktree_keccak320_domain() : 0x01;
    for (int i = 0; i < MAXN; i++) sponge(ref + no * i, no, in + ni * i, ni, pad, rate);
    int ok = 1;
    for (int n = 0; n <= MAXN && ok; n++) {
        memset(out, 0xEE, sizeof out);
        f(out, in, n);
        if (memcmp(out, ref, no * n)) { printf("    mismatch at count=%d\n", n); ok = 0; }
        for (size_t j = no * n; j < sizeof out; j++)
            if (out[j] != 0xEE) { printf("    wrote past end at count=%d\n", n); ok = 0; break; }
    }
    /* unaligned buffers */
    for (int off = 1; off < 8 && ok; off++) {
        memcpy(ip + off, in, ni * 37);
        f(out + off, ip + off, 37);
        if (memcmp(out + off, ref, no * 37)) { printf("    unaligned mismatch off=%d\n", off); ok = 0; }
    }
    /* in place: output == input (layer reduction) */
    memcpy(ip, in, MAXN * ni);
    f(ip, ip, MAXN);
    if (ok && memcmp(ip, ref, no * MAXN)) { printf("    in-place mismatch\n"); ok = 0; }
    printf("  %-48s [ %s ]\n", name, ok ? "OK" : "FAIL");
    if (!ok) fails++;
}

/* a kernel and its keccak320 twin */
#define test_backend(name, k)                                              \
    do {                                                                   \
        test_backend_n("keccak256 " name, keccaktree_keccak256_##k, 64, 32); \
        test_backend_n("keccak320 " name, keccaktree_keccak320_##k, 80, 40); \
    } while (0)

int main(void) {
    test_reference();
    printf("backends vs reference (count 0..%d, unaligned, in-place), keccak320 domain 0x%02x, rate %u\n", MAXN,
           keccaktree_keccak320_domain(), keccaktree_keccak320_rate());
    test_backend("generic", generic);
    keccaktree_init(NULL);
    test_backend_n("keccaktree_hash (auto-detected)", keccaktree_hash, 64, 32);
    keccaktree_init320(NULL);
    test_backend_n("keccaktree_hash320 (auto-detected)", keccaktree_hash320, 80, 40);
#ifdef __x86_64__
    uint32_t a = 0, b = 0, c = 0, d = 0;
    __get_cpuid_count(7, 0, &a, &b, &c, &d);
    if ((b & bit_BMI) && (b & bit_BMI2)) {
        test_backend("x86_x1", x86_x1);
    } else {
        printf("  %-48s [ no CPU support ]\n", "x86_x1");
    }
    if ((b & bit_AVX2) && (b & bit_BMI) && (b & bit_BMI2)) {
        test_backend("avx2_x2", avx2_x2);
        test_backend("avx2_x4", avx2_x4);
        test_backend("avx2_x8", avx2_x8);
        test_backend("avx2_x5", avx2_x5);
        test_backend("avx2_x6", avx2_x6);
        test_backend("avx2_x9", avx2_x9);
        test_backend("avx2_x10", avx2_x10);
        /* the per-core dispatcher needs RDPID; it runs on any such CPU,
         * hybrid or not (whatever leaf 1AH reads there, it picks avx2_x8
         * or avx2_x6) */
        if (c & (1u << 22)) test_backend("avx2_hybrid", avx2_hybrid);
        else printf("  %-48s [ no CPU support ]\n", "avx2_hybrid");
    } else {
        printf("  %-48s [ no CPU support ]\n", "avx2");
    }
    /* the AVX-512 kernels hand single nodes to x86_x1 too */
    if ((b & bit_AVX512F) && (b & bit_AVX512VL) && (b & bit_AVX512BW) && (b & bit_BMI) && (b & bit_BMI2)) {
        test_backend("avx512vl_x4", avx512vl_x4);
        test_backend("avx512_x8", avx512_x8);
        test_backend("avx512_x9", avx512_x9);
        test_backend("avx512vl_x4d", avx512vl_x4d);
        test_backend("avx512_x8d", avx512_x8d);
        test_backend("avx512_x9d", avx512_x9d);
    } else {
        printf("  %-48s [ no CPU support ]\n", "avx512");
    }
#endif
#ifdef __aarch64__
    test_backend("neon_x2", neon_x2);
    test_backend("scalar_x1", scalar_x1);
    test_backend("neon_x3", neon_x3);
    if (getenv("KT_TEST_SHA3")) {
        test_backend("sha3_x2", sha3_x2);
        test_backend("sha3_x3", sha3_x3);
        test_backend("sha3_x3r", sha3_x3r);
        test_backend("sha3_x3u", sha3_x3u);
        test_backend("sha3_x3s", sha3_x3s);
    } else {
        printf("  %-48s [ skipped, set KT_TEST_SHA3=1 on FEAT_SHA3 CPUs ]\n", "sha3_*");
    }
#endif
#if defined(__riscv) && __riscv_xlen == 64
    test_backend("rv64_x1", rv64_x1);
    /* the extension kernels only where qemu / the CPU has the extension:
     * KT_TEST_ZBB=1, KT_TEST_RVV=1, KT_TEST_ZVKB=1 */
    if (getenv("KT_TEST_ZBB")) test_backend("zbb_x1", zbb_x1);
    else printf("  %-48s [ skipped, set KT_TEST_ZBB=1 on Zbb CPUs ]\n", "zbb_x1");
    if (getenv("KT_TEST_RVV")) test_backend("rvv", rvv);
    else printf("  %-48s [ skipped, set KT_TEST_RVV=1 on RVV 1.0 CPUs ]\n", "rvv");
    if (getenv("KT_TEST_ZVKB")) test_backend("rvv_zvkb", rvv_zvkb);
    else printf("  %-48s [ skipped, set KT_TEST_ZVKB=1 on RVV + Zvkb CPUs ]\n", "rvv_zvkb");
#endif
    printf(fails ? "\n%d FAILED\n" : "\nall passed\n", fails);
    return fails != 0;
}
