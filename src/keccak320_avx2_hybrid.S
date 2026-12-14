/*
 * void keccaktree_keccak320_avx2_hybrid(unsigned char *output,
 *                              const unsigned char *input, uint64_t count)
 *
 * The keccak320 twin of keccak256_avx2_hybrid.S: the same source with 80-byte
 * nodes and 40-byte digests (keccak_variant.h).
 */
#define KT320
#include "keccak256_avx2_hybrid.S"
