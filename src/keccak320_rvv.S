/*
 * void keccaktree_keccak320_rvv(unsigned char *output,
 *                              const unsigned char *input, uint64_t count)
 *
 * The keccak320 twin of keccak256_rvv.S: the same source with 80-byte
 * nodes and 40-byte digests (keccak_variant.h).
 */
#define KT320
#include "keccak256_rvv.S"
