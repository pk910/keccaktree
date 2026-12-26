/*
 * The two hashes every kernel is built for, from the same source:
 *
 *   keccak256   64-byte node -> 32-byte digest (Ethereum keccak256)
 *   keccak320   80-byte node -> 40-byte digest (KT320 defined: each
 *               kernel has a keccak320_<kernel>.S that defines it and
 *               includes keccak256_<kernel>.S)
 *
 * Both are one Keccak-f[1600] permutation per node: the node, a domain
 * byte, zeros and 0x80 in the last byte of the rate. keccak320 absorbs ten
 * lanes instead of eight and squeezes five instead of four.
 *
 * keccak256 is fixed (domain byte 0x01, rate 136). keccak320 has two
 * parameters, both set here for the whole library:
 *
 *   KT320_DS    the domain byte. 0x1f (the default) is SHAKE: at rate 136
 *               keccak320(x) is SHAKE256(x) with 40 bytes of output. 0x01
 *               is the padding of keccak256: at rate 136 the first 32
 *               bytes of keccak320(x) are keccak256(x). 0x06 is SHA-3's.
 *   KT320_RATE  the rate in bytes. 136 (the default) is the sponge of
 *               SHAKE256 and keccak256, capacity 512. 120 is capacity 640,
 *               twice the digest size as in the Keccak-n family.
 *
 * Nothing depends on them but the constant in lane 10 and the lane the
 * final padding bit goes to. Preprocessor only: included from C and from
 * assembly.
 */
#ifndef KECCAK_VARIANT_H
#define KECCAK_VARIANT_H

#ifndef KT320_RATE
#define KT320_RATE 136
#endif
#if KT320_RATE != 136 && KT320_RATE != 120
#error "KT320_RATE must be 136 or 120"
#endif

#ifndef KT320_DS
#define KT320_DS 0x1f
#endif
#if KT320_DS != 0x1f && KT320_DS != 0x01 && KT320_DS != 0x06
#error "KT320_DS must be 0x1f (SHAKE), 0x01 (Keccak) or 0x06 (SHA-3)"
#endif

#ifdef KT320
#define KT_DS		KT320_DS		/* byte after the data */
#define KT_FN(kernel)	keccaktree_keccak320_##kernel
#define KT_UFN(kernel)	_keccaktree_keccak320_##kernel	/* Mach-O symbol */
#define KT_NODE_IN	80			/* bytes per node */
#define KT_NODE_OUT	40			/* bytes per digest */
#define KT_IN_LANES	10
#define KT_OUT_LANES	5
#if KT320_RATE == 136			/* lane with the final 0x80 */
#define KT_PAD_LANE	16
#else
#define KT_PAD_LANE	14
#endif
#else
#define KT_DS		0x01
#define KT_FN(kernel)	keccaktree_keccak256_##kernel
#define KT_UFN(kernel)	_keccaktree_keccak256_##kernel
#define KT_NODE_IN	64
#define KT_NODE_OUT	32
#define KT_IN_LANES	8
#define KT_OUT_LANES	4
#define KT_PAD_LANE	16
#endif

#endif
