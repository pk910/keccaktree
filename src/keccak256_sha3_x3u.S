/*
 * void keccaktree_keccak256_sha3_x3u(unsigned char *output,
 *                                    const unsigned char *input, uint64_t count)
 *
 * keccak256_sha3_x3 for cores that run SHA3 instructions on more than one
 * vector pipe (Neoverse V3): the same two vector nodes and lazy-rotation
 * scalar node, with every chi output a single BCAX (CHI_SPLIT 0: 64 SHA3
 * instructions per round instead of 44 + 43 plain ones). The BIC + EOR
 * pairs of sha3_x3 buy a second pipe on N2/V1/V2 and only cost instructions
 * here; ns per node at 1024 nodes, keccak256:
 *
 *                             sha3_x3   sha3_x3r   sha3_x3u
 *   Graviton5 (Neoverse V3)     62.9      57.8       51.4
 *   Cobalt 200 (Neoverse V3)   106.4      85.8       82.3
 *
 * Every split output costs 2.0..2.6 ns on Graviton5 and 6 ns on Cobalt 200
 * (masks 1, 3, 7, 15 and 31, and 6 and 12, were measured on both). On
 * Graviton5 the kernel runs at the core's dispatch width.
 *
 * Two remaining nodes go to keccak256_sha3_x2 (Graviton5: 77.9 ns per node
 * against 125.3 for two scalar nodes, Cobalt 200: 128.0 against 128.8), a
 * single one to keccak256_scalar_x1, which sha3_x2 would pad to a pair
 * (155.7 and 256.0 ns against 125.3 and 129.0).
 */
#define SHA3_X3_SPLIT		0
#define SHA3_X3_PAIR_TAIL
#define KERNEL_NAME		KT_FN(sha3_x3u)
#include "keccak256_sha3_x3.S"
