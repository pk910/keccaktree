/*
 * void keccaktree_keccak256_sha3_x3(unsigned char *output,
 *                                   const unsigned char *input, uint64_t count)
 *
 * keccak256 (Ethereum, pad 0x01) of count 64-byte nodes, 3 at a time on
 * cores with FEAT_SHA3 whose integer pipes would otherwise idle (Neoverse
 * V1/N2/V2, Graviton 3/4): two nodes in the vector registers
 * (keccak256_neon.inc, keccak256_sha3.inc) and one in the general
 * registers with lazy rotations (keccak256_scalar.inc, as
 * keccak256_scalar_x1.S), their rounds interleaved. Fewer than 3
 * remaining nodes go to keccak256_scalar_x1, which takes as long for them.
 *
 * These cores issue all SHA3 instructions on one vector pipe, one per
 * cycle, and the vector stream of sha3_x2 is exactly that: 64 SHA3
 * instructions per round. Here it uses the pipelined round of
 * keccak256_sha3.inc with chi outputs 0..3 of every row as BIC + EOR for
 * the second pipe (CHI_SPLIT 15: 44 SHA3 + 43 plain instructions per
 * round). On Neoverse N2 that takes sha3_x3 from 148 to 122 ns per node;
 * every other mask and the unpipelined order were measured slower
 * (which outputs are split matters, 2..4 of them is the useful range).
 *
 * Each ROUND3 line names the 25 lane registers and the free pair of the
 * vector stream, then the 25 lane registers and the five parity registers
 * of the scalar stream.
 */
#ifdef __aarch64__
.arch armv8.2-a+sha3
#include "keccak256_arm_frame.inc"
#define OUT_SLOT	160
#define OUT_OFF		(2*KT_NODE_OUT)
/* the scalar D4 stays two EORs per lane: with the vector stream at the
 * dispatch width, the spill's store and load cost more than the four ALU
 * instructions they save (Neoverse N2: 121.1 vs 121.8 ns per node) */
#define SCALAR_D4_SPILL	0
#include "keccak256_scalar.inc"

#ifndef SHA3_X3_SPLIT
#define SHA3_X3_SPLIT	15
#endif
#define CHI_SPLIT	SHA3_X3_SPLIT
#ifndef KERNEL_NAME
#define KERNEL_NAME	KT_FN(sha3_x3)
#endif
#include "keccak256_neon.inc"
#include "keccak256_sha3.inc"

/* one round of both streams: the vector pieces (chi of the previous row 4
 * with the parities, D, rho of row 0, then each row's chi within the next
 * row's rho) with the scalar theta, rho and chi rows in the gaps */
.macro ROUND3 r, ARGS, SARGS
	THETA_IA	PASS
	STHETA_C01	SPASS
	STHETA_C2	SPASS
	THETA_IB	\r, PASS
	STHETA_C3	SPASS
	STHETA_C4	SPASS
	RHO_ROW		\a0, \a6, \a12, \a18, \a24, D0, D1, D2, D3, D4, 0, 44, 43, 21, 14, \p
	STHETA_COL4	SPASS
	ROW_I		\a0, \a6, \a12, \a18, \a24, \p, \q, \a3, \a9, \a10, \a16, \a22, D3, D4, D0, D1, D2, 28, 20, 3, 45, 61, \q
	STHETA_D	SPASS
	SRHO_ROWS01	SPASS
	ROW_I		\a3, \a9, \a10, \a16, \a22, \a18, \a24, \a1, \a7, \a13, \a19, \a20, D1, D2, D3, D4, D0, 1, 6, 25, 8, 18
	SRHO_ROWS234	SPASS
	ROW_I		\a1, \a7, \a13, \a19, \a20, \a16, \a22, \a4, \a5, \a11, \a17, \a23, D4, D0, D1, D2, D3, 27, 36, 10, 15, 56
	SCHI_ROW0	\r, SPASS
	ROW_I		\a4, \a5, \a11, \a17, \a23, \a19, \a20, \a2, \a8, \a14, \a15, \a21, D2, D3, D4, D0, D1, 62, 55, 39, 41, 2
	SCHI_ROW1	SPASS
	SCHI_ROW2	SPASS
	SCHI_ROW3	SPASS
	SRHO_LANE2	SPASS
	SCHI_ROW4	SPASS
	SNEXT
.endm

.macro LAST_ROUND3 ARGS, SARGS
	LAST_ROUND_I	PASS
	SLAST_ROUND	SPASS
.endm

	FUNCTION KERNEL_NAME
	cmp		x2, #3
	b.lo		3f
	stp		x29, x30, [sp, #-192]!
	stp		x19, x20, [sp, #16]
	stp		x21, x22, [sp, #32]
	stp		x23, x24, [sp, #48]
	stp		x25, x26, [sp, #64]
	stp		x27, x28, [sp, #80]
	stp		d8, d9, [sp, #96]
	stp		d10, d11, [sp, #112]
	stp		d12, d13, [sp, #128]
	stp		d14, d15, [sp, #144]
1:
	stp		x0, x1, [sp, #160]
	str		x2, [sp, #176]
	add		x3, x1, #KT_NODE_IN
	LOAD_X2		x1, x3
	add		x1, x1, #2*KT_NODE_IN
	SLOAD		x1
	movi		v21.2d, #0
	FIRST_ROUND_PRE
	SFIRST_ROUND
	ROUND3		1, 30, 31, 12, 0, 6, 18, 24, 10, 3, 9, 16, 22, 13, 1, 7, 19, 20, 11, 4, 5, 17, 23, 14, 2, 8, 15, 21, 29, 30, 12, 0, 6, 19, 25, 10, 3, 9, 16, 23, 13, 1, 7, 20, 21, 11, 4, 5, 17, 24, 14, 2, 8, 26, 27, 28, 15, 22
	ROUND3		2, 15, 21, 13, 30, 24, 4, 8, 16, 0, 9, 20, 14, 1, 31, 10, 5, 17, 22, 6, 18, 11, 2, 7, 12, 3, 19, 23, 15, 22, 13, 29, 25, 4, 8, 16, 0, 9, 21, 14, 1, 30, 10, 5, 17, 23, 6, 19, 11, 2, 7, 12, 3, 26, 27, 28, 20, 24
	ROUND3		3, 19, 23, 1, 15, 8, 6, 3, 20, 30, 9, 17, 7, 31, 21, 16, 18, 11, 14, 24, 4, 22, 12, 10, 13, 0, 5, 2, 20, 24, 1, 15, 8, 6, 3, 21, 29, 9, 17, 7, 30, 22, 16, 19, 11, 14, 25, 4, 23, 12, 10, 13, 0, 26, 27, 28, 5, 2
	ROUND3		4, 5, 2, 31, 19, 3, 24, 0, 17, 15, 9, 11, 10, 21, 23, 20, 4, 22, 7, 8, 6, 14, 13, 16, 1, 30, 18, 12, 5, 2, 30, 20, 3, 25, 0, 17, 15, 9, 11, 10, 22, 24, 21, 4, 23, 7, 8, 6, 14, 13, 16, 1, 29, 26, 27, 28, 19, 12
	ROUND3		5, 18, 12, 21, 5, 0, 8, 30, 11, 19, 9, 22, 16, 23, 2, 17, 6, 14, 10, 3, 24, 7, 1, 20, 31, 15, 4, 13, 19, 12, 22, 5, 0, 8, 29, 11, 20, 9, 23, 16, 24, 2, 17, 6, 14, 10, 3, 25, 7, 1, 21, 30, 15, 26, 27, 28, 4, 13
	ROUND3		6, 4, 13, 23, 18, 30, 3, 15, 22, 5, 9, 14, 20, 2, 12, 11, 24, 7, 16, 0, 8, 10, 31, 17, 21, 19, 6, 1, 4, 13, 24, 19, 29, 3, 15, 23, 5, 9, 14, 21, 2, 12, 11, 25, 7, 16, 0, 8, 10, 30, 17, 22, 20, 26, 27, 28, 6, 1
	ROUND3		7, 6, 1, 2, 4, 15, 0, 19, 14, 18, 9, 7, 17, 12, 13, 22, 8, 10, 20, 30, 3, 16, 21, 11, 23, 5, 24, 31, 6, 1, 2, 4, 15, 0, 20, 14, 19, 9, 7, 17, 12, 13, 23, 8, 10, 21, 29, 3, 16, 22, 11, 24, 5, 26, 27, 28, 25, 30
	ROUND3		8, 24, 31, 12, 6, 19, 30, 5, 7, 4, 9, 10, 11, 13, 1, 14, 3, 16, 17, 15, 0, 20, 23, 22, 2, 18, 8, 21, 25, 30, 12, 6, 20, 29, 5, 7, 4, 9, 10, 11, 13, 1, 14, 3, 16, 17, 15, 0, 21, 24, 23, 2, 19, 26, 27, 28, 8, 22
	ROUND3		9, 8, 21, 13, 24, 5, 15, 18, 10, 6, 9, 16, 22, 1, 31, 7, 0, 20, 11, 19, 30, 17, 2, 14, 12, 4, 3, 23, 8, 22, 13, 25, 5, 15, 19, 10, 6, 9, 16, 23, 1, 30, 7, 0, 21, 11, 20, 29, 17, 2, 14, 12, 4, 26, 27, 28, 3, 24
	ROUND3		10, 3, 23, 1, 8, 18, 19, 4, 16, 24, 9, 20, 14, 31, 21, 10, 30, 17, 22, 5, 15, 11, 12, 7, 13, 6, 0, 2, 3, 24, 1, 8, 19, 20, 4, 16, 25, 9, 21, 14, 30, 22, 10, 29, 17, 23, 5, 15, 11, 12, 7, 13, 6, 26, 27, 28, 0, 2
	ROUND3		11, 0, 2, 31, 3, 4, 5, 6, 20, 8, 9, 17, 7, 21, 23, 16, 15, 11, 14, 18, 19, 22, 13, 10, 1, 24, 30, 12, 0, 2, 30, 3, 4, 5, 6, 21, 8, 9, 17, 7, 22, 24, 16, 15, 11, 14, 19, 20, 23, 13, 10, 1, 25, 26, 27, 28, 29, 12
	ROUND3		12, 30, 12, 21, 0, 6, 18, 24, 17, 3, 9, 11, 10, 23, 2, 20, 19, 22, 7, 4, 5, 14, 1, 16, 31, 8, 15, 13, 29, 12, 22, 0, 6, 19, 25, 17, 3, 9, 11, 10, 24, 2, 21, 20, 23, 7, 4, 5, 14, 1, 16, 30, 8, 26, 27, 28, 15, 13
	ROUND3		13, 15, 13, 23, 30, 24, 4, 8, 11, 0, 9, 22, 16, 2, 12, 17, 5, 14, 10, 6, 18, 7, 31, 20, 21, 3, 19, 1, 15, 13, 24, 29, 25, 4, 8, 11, 0, 9, 23, 16, 2, 12, 17, 5, 14, 10, 6, 19, 7, 30, 21, 22, 3, 26, 27, 28, 20, 1
	ROUND3		14, 19, 1, 2, 15, 8, 6, 3, 22, 30, 9, 14, 20, 12, 13, 11, 18, 7, 16, 24, 4, 10, 21, 17, 23, 0, 5, 31, 20, 1, 2, 15, 8, 6, 3, 23, 29, 9, 14, 21, 12, 13, 11, 19, 7, 16, 25, 4, 10, 22, 17, 24, 0, 26, 27, 28, 5, 30
	ROUND3		15, 5, 31, 12, 19, 3, 24, 0, 14, 15, 9, 7, 17, 13, 1, 22, 4, 10, 20, 8, 6, 16, 23, 11, 2, 30, 18, 21, 5, 30, 12, 20, 3, 25, 0, 14, 15, 9, 7, 17, 13, 1, 23, 4, 10, 21, 8, 6, 16, 24, 11, 2, 29, 26, 27, 28, 19, 22
	ROUND3		16, 18, 21, 13, 5, 0, 8, 30, 7, 19, 9, 10, 11, 1, 31, 14, 6, 16, 17, 3, 24, 20, 2, 22, 12, 15, 4, 23, 19, 22, 13, 5, 0, 8, 29, 7, 20, 9, 10, 11, 1, 30, 14, 6, 16, 17, 3, 25, 21, 2, 23, 12, 15, 26, 27, 28, 4, 24
	ROUND3		17, 4, 23, 1, 18, 30, 3, 15, 10, 5, 9, 16, 22, 31, 21, 7, 24, 20, 11, 0, 8, 17, 12, 14, 13, 19, 6, 2, 4, 24, 1, 19, 29, 3, 15, 10, 5, 9, 16, 23, 30, 22, 7, 25, 21, 11, 0, 8, 17, 12, 14, 13, 20, 26, 27, 28, 6, 2
	ROUND3		18, 6, 2, 31, 4, 15, 0, 19, 16, 18, 9, 20, 14, 21, 23, 10, 8, 17, 22, 30, 3, 11, 13, 7, 1, 5, 24, 12, 6, 2, 30, 4, 15, 0, 20, 16, 19, 9, 21, 14, 22, 24, 10, 8, 17, 23, 29, 3, 11, 13, 7, 1, 5, 26, 27, 28, 25, 12
	ROUND3		19, 24, 12, 21, 6, 19, 30, 5, 20, 4, 9, 17, 7, 23, 2, 16, 3, 11, 14, 15, 0, 22, 1, 10, 31, 18, 8, 13, 25, 12, 22, 6, 20, 29, 5, 21, 4, 9, 17, 7, 24, 2, 16, 3, 11, 14, 15, 0, 23, 1, 10, 30, 19, 26, 27, 28, 8, 13
	ROUND3		20, 8, 13, 23, 24, 5, 15, 18, 17, 6, 9, 11, 10, 2, 12, 20, 0, 22, 7, 19, 30, 14, 31, 16, 21, 4, 3, 1, 8, 13, 24, 25, 5, 15, 19, 17, 6, 9, 11, 10, 2, 12, 21, 0, 23, 7, 20, 29, 14, 30, 16, 22, 4, 26, 27, 28, 3, 1
	ROUND3		21, 3, 1, 2, 8, 18, 19, 4, 11, 24, 9, 22, 16, 12, 13, 17, 30, 14, 10, 5, 15, 7, 21, 20, 23, 6, 0, 31, 3, 1, 2, 8, 19, 20, 4, 11, 25, 9, 23, 16, 12, 13, 17, 29, 14, 10, 5, 15, 7, 22, 21, 24, 6, 26, 27, 28, 0, 30
	ROUND3		22, 0, 31, 12, 3, 4, 5, 6, 22, 8, 9, 14, 20, 13, 1, 11, 15, 7, 16, 18, 19, 10, 23, 17, 2, 24, 30, 21, 0, 30, 12, 3, 4, 5, 6, 23, 8, 9, 14, 21, 13, 1, 11, 15, 7, 16, 19, 20, 10, 24, 17, 2, 25, 26, 27, 28, 29, 22
	LAST_ROUND3	30, 21, 13, 0, 6, 18, 24, 14, 3, 9, 7, 17, 1, 31, 22, 19, 10, 20, 4, 5, 16, 2, 11, 12, 8, 15, 23, 29, 22, 13, 0, 6, 19, 25, 14, 3, 9, 7, 17, 1, 30, 23, 20, 10, 21, 4, 5, 16, 2, 11, 12, 8, 26, 27, 28, 15, 24
	ldp		x0, x1, [sp, #160]
	ldr		x2, [sp, #176]
	stp		q25, q26, [x0]
#ifdef KT320
	str		d24, [x0, #32]
	stur		q27, [x0, #40]
	stur		q28, [x0, #56]
	add		x3, x0, #72
	st1		{v24.d}[1], [x3]
#else
	stp		q27, q28, [x0, #32]
#endif
	add		x0, x0, #3*KT_NODE_OUT
	add		x1, x1, #3*KT_NODE_IN
	sub		x2, x2, #3
	cmp		x2, #3
	b.hs		1b
	ldp		x19, x20, [sp, #16]
	ldp		x21, x22, [sp, #32]
	ldp		x23, x24, [sp, #48]
	ldp		x25, x26, [sp, #64]
	ldp		x27, x28, [sp, #80]
	ldp		d8, d9, [sp, #96]
	ldp		d10, d11, [sp, #112]
	ldp		d12, d13, [sp, #128]
	ldp		d14, d15, [sp, #144]
	ldp		x29, x30, [sp], #192
	cbz		x2, 2f
3:
#ifdef SHA3_X3_PAIR_TAIL
	cmp		x2, #2
	b.ne		4f
#ifdef __APPLE__
	b		KT_UFN(sha3_x2)
#else
	b		KT_FN(sha3_x2)
#endif
4:
#endif
#ifdef __APPLE__
	b		KT_UFN(scalar_x1)
#else
	b		KT_FN(scalar_x1)
#endif
2:
	ret
	END_FUNCTION KERNEL_NAME

	KECCAK_RC
	GNU_STACK_NOTE
#endif
