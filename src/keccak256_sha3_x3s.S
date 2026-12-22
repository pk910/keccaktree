/*
 * void keccaktree_keccak256_sha3_x3s(unsigned char *output,
 *                                    const unsigned char *input, uint64_t count)
 *
 * keccak256_sha3_x3 with all five chi outputs of a row as BIC + EOR
 * (CHI_SPLIT 31: 24 SHA3 + 83 plain instructions per round) for Neoverse
 * V2, which has four vector pipes for the plain ones and still a single
 * one for SHA3. ns per node at 1024 nodes on Graviton4 (keccak256 /
 * keccak320):
 *
 *   sha3_x3 (CHI_SPLIT 15)   124.5 / 126.4
 *   sha3_x3s                 116.1 / 116.2     1.07x / 1.09x
 *
 * and 137.5, 151.4, 166.5 and 177.8 for the masks 7, 3, 1 and 0. Neoverse
 * V1 (Graviton3) has two vector pipes and is no faster with it (148.7
 * against 147.8, keccak320 163.0 against 161.0), Neoverse N2 keeps mask 15
 * (keccak256_sha3_x3.S), and Neoverse V3 loses 2..6 ns with every split
 * output (keccak256_sha3_x3u.S).
 */
#define SHA3_X3_SPLIT		31
#define KERNEL_NAME		KT_FN(sha3_x3s)
#include "keccak256_sha3_x3.S"
