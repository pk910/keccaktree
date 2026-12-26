/*
 * void keccaktree_keccak256_avx512vl_x4(unsigned char *output,
 *                                       const unsigned char *input, uint64_t count)
 *
 * keccak256 (Ethereum, pad 0x01) of count 64-byte nodes, 4 at a time: node j
 * of a batch lives in qword lane j of every ymm register. AVX-512F + VL
 * (vprolq, vpternlogq and ymm16..31 on 256-bit vectors). Same rounds as the
 * zmm kernel (keccak256_avx512.inc; keccak256_avx512vl_x4d.S builds this
 * file with the D-form rounds of keccak256_avx512d.inc). Used on Intel
 * client cores, whose 512-bit ALU is a single port, and for the last 2..4
 * nodes of the zmm one.
 * A single node (a whole call or the last one) goes to
 * keccaktree_keccak256_x86_x1 (BMI1 + BMI2; keccaktree_detect checks).
 */
#ifdef __x86_64__
.intel_syntax noprefix

#define NODES		4
#define VBYTES		32
#define VR		ymm
#define VREG(n)		VREG_(n)
#define VREG_(n)	ymm##n
#define VMEM(i)		ymmword ptr [r9 + 32*(i)]
#define RC(r)		qword ptr [rip + .LKECCAK_RC + 8*(r)]{1to4}
#define K1		qword ptr [rip + .LK1]{1to4}
#define KDS		qword ptr [rip + .LKDS]{1to4}
#define K63		qword ptr [rip + .LK63]{1to4}
#define RCP		r8
#define RCL(k)		qword ptr [RCP + 8*(k)]{1to4}
#define LOOP_CNT	r9 + 10*32
#define SLOTS		(10*32 + 64)
#define ROT8		ymmword ptr [rip + .LROT8]
#define ROT56		ymmword ptr [rip + .LROT56]
#define SMALL_TAIL_X1	KT_FN(x86_x1)	/* a single node: scalar */

#include "keccak256_x86_frame.inc"
#ifdef KT_DFORM
#include "keccak256_avx512d.inc"
#else
#include "keccak256_avx512.inc"
#endif

/* digest words o0..o3 (4 nodes each) -> 4 x 32 bytes at [BOUT], with the
 * scratch registers s0..s7 (any eight others; the D-form rounds pass eight
 * dead ones, see the zmm kernel) */
#ifdef KT320
.macro OUTPUT o0, o1, o2, o3, o4, s0=25, s1=26, s2=27, s3=28, s4=0, s5=1, s6=2, s7=3
	/* keccak320: word 4 of the four digests first (the scratch registers
	 * below may include o4's) */
	vextracti32x4	xmm\s0, ymm\o4, 1
	vmovq		qword ptr [BOUT + 0*40 + 32], xmm\o4
	vmovhpd		qword ptr [BOUT + 1*40 + 32], xmm\o4
	vmovq		qword ptr [BOUT + 2*40 + 32], xmm\s0
	vmovhpd		qword ptr [BOUT + 3*40 + 32], xmm\s0
#else
.macro OUTPUT o0, o1, o2, o3, s0=25, s1=26, s2=27, s3=28, s4=0, s5=1, s6=2, s7=3
#endif
	vpunpcklqdq	VR\s0, VR\o0, VR\o1		/* n0, n2: w0 w1 */
	vpunpckhqdq	VR\s1, VR\o0, VR\o1		/* n1, n3: w0 w1 */
	vpunpcklqdq	VR\s2, VR\o2, VR\o3		/* n0, n2: w2 w3 */
	vpunpckhqdq	VR\s3, VR\o2, VR\o3		/* n1, n3: w2 w3 */
	vshufi64x2	VR\s4, VR\s0, VR\s2, 0x0	/* node 0 */
	vshufi64x2	VR\s5, VR\s1, VR\s3, 0x0	/* node 1 */
	vshufi64x2	VR\s6, VR\s0, VR\s2, 0x3	/* node 2 */
	vshufi64x2	VR\s7, VR\s1, VR\s3, 0x3	/* node 3 */
	vmovdqu64	ymmword ptr [BOUT + 0*KT_NODE_OUT], VR\s4
	vmovdqu64	ymmword ptr [BOUT + 1*KT_NODE_OUT], VR\s5
	vmovdqu64	ymmword ptr [BOUT + 2*KT_NODE_OUT], VR\s6
	vmovdqu64	ymmword ptr [BOUT + 3*KT_NODE_OUT], VR\s7
.endm

#ifdef KT320
/* keccak320: the ten words of the four 80-byte nodes at [BIN] into the
 * registers d0..d9 (word j of nodes 0..3 in d_j; none of them ymm8..11):
 * words 0..7 as two 4x4 transposes like the keccak256 batch below, words 8
 * and 9 from the last 16 bytes of each node (nodes 0, 2 in ymm8, nodes 1,
 * 3 in ymm9, then one unpack each). */
.macro LOAD320 d0, d1, d2, d3, d4, d5, d6, d7, d8, d9
	kmovw		k1, word ptr [rip + .LODD]
	vmovdqu64	ymm8, ymmword ptr [BIN + 0*80]		/* n0 w0 w2 */
	vmovdqu64	ymm8{k1}, ymmword ptr [BIN + 1*80 - 8]	/* n1 w0 w2 */
	vmovdqu64	ymm9, ymmword ptr [BIN + 0*80 + 8]	/* n0 w1 w3 */
	vmovdqu64	ymm9{k1}, ymmword ptr [BIN + 1*80]	/* n1 w1 w3 */
	vmovdqu64	ymm10, ymmword ptr [BIN + 2*80]
	vmovdqu64	ymm10{k1}, ymmword ptr [BIN + 3*80 - 8]
	vmovdqu64	ymm11, ymmword ptr [BIN + 2*80 + 8]
	vmovdqu64	ymm11{k1}, ymmword ptr [BIN + 3*80]
	vshufi64x2	VR\d0, ymm8, ymm10, 0x0
	vshufi64x2	VR\d2, ymm8, ymm10, 0x3
	vshufi64x2	VR\d1, ymm9, ymm11, 0x0
	vshufi64x2	VR\d3, ymm9, ymm11, 0x3
	vmovdqu64	ymm8, ymmword ptr [BIN + 0*80 + 32]	/* words 4..7 */
	vmovdqu64	ymm8{k1}, ymmword ptr [BIN + 1*80 + 24]
	vmovdqu64	ymm9, ymmword ptr [BIN + 0*80 + 40]
	vmovdqu64	ymm9{k1}, ymmword ptr [BIN + 1*80 + 32]
	vmovdqu64	ymm10, ymmword ptr [BIN + 2*80 + 32]
	vmovdqu64	ymm10{k1}, ymmword ptr [BIN + 3*80 + 24]
	vmovdqu64	ymm11, ymmword ptr [BIN + 2*80 + 40]
	vmovdqu64	ymm11{k1}, ymmword ptr [BIN + 3*80 + 32]
	vshufi64x2	VR\d4, ymm8, ymm10, 0x0
	vshufi64x2	VR\d6, ymm8, ymm10, 0x3
	vshufi64x2	VR\d5, ymm9, ymm11, 0x0
	vshufi64x2	VR\d7, ymm9, ymm11, 0x3
	vmovdqu64	xmm8, xmmword ptr [BIN + 0*80 + 64]	/* (w8, w9) */
	vmovdqu64	xmm9, xmmword ptr [BIN + 1*80 + 64]
	vinserti32x4	ymm8, ymm8, xmmword ptr [BIN + 2*80 + 64], 1
	vinserti32x4	ymm9, ymm9, xmmword ptr [BIN + 3*80 + 64], 1
	vpunpcklqdq	VR\d8, ymm8, ymm9
	vpunpckhqdq	VR\d9, ymm8, ymm9
.endm
#endif

.text
.p2align 6
/* one batch: 4 nodes at [BIN] -> 4 digests at [BOUT] */
.Lbatch:
#ifdef KT320
	LOAD320		KT320_DATA
	KT320_INIT
#else
	/* two 4x4 qword transposes: VREG(j) = word j of nodes 0..3. The first
	 * level is done in the load unit (see the zmm kernel): node 2i, then a
	 * merge-masked load of node 2i+1 shifted by one qword into the odd
	 * lanes (k1). */
	kmovw		k1, word ptr [rip + .LODD]
	vmovdqu64	ymm24, ymmword ptr [BIN + 0*64]		/* n0 w0 w2 */
	vmovdqu64	ymm24{k1}, ymmword ptr [BIN + 1*64 - 8]	/* n1 w0 w2 */
	vmovdqu64	ymm25, ymmword ptr [BIN + 0*64 + 8]	/* n0 w1 w3 */
	vmovdqu64	ymm25{k1}, ymmword ptr [BIN + 1*64]	/* n1 w1 w3 */
	vmovdqu64	ymm26, ymmword ptr [BIN + 2*64]
	vmovdqu64	ymm26{k1}, ymmword ptr [BIN + 3*64 - 8]
	vmovdqu64	ymm27, ymmword ptr [BIN + 2*64 + 8]
	vmovdqu64	ymm27{k1}, ymmword ptr [BIN + 3*64]
	vshufi64x2	ymm0, ymm24, ymm26, 0x0
	vshufi64x2	ymm2, ymm24, ymm26, 0x3
	vshufi64x2	ymm1, ymm25, ymm27, 0x0
	vshufi64x2	ymm3, ymm25, ymm27, 0x3
	vmovdqu64	ymm24, ymmword ptr [BIN + 0*64 + 32]	/* words 4..7 */
	vmovdqu64	ymm24{k1}, ymmword ptr [BIN + 1*64 + 24]
	vmovdqu64	ymm25, ymmword ptr [BIN + 0*64 + 40]
	vmovdqu64	ymm25{k1}, ymmword ptr [BIN + 1*64 + 32]
	vmovdqu64	ymm26, ymmword ptr [BIN + 2*64 + 32]
	vmovdqu64	ymm26{k1}, ymmword ptr [BIN + 3*64 + 24]
	vmovdqu64	ymm27, ymmword ptr [BIN + 2*64 + 40]
	vmovdqu64	ymm27{k1}, ymmword ptr [BIN + 3*64 + 32]
	vshufi64x2	ymm4, ymm24, ymm26, 0x0
	vshufi64x2	ymm6, ymm24, ymm26, 0x3
	vshufi64x2	ymm5, ymm25, ymm27, 0x0
	vshufi64x2	ymm7, ymm25, ymm27, 0x3
#endif
#if defined(KT_DFORM)
	KECCAK_F_D_LOOP
#elif defined(KT_AVX512_UNROLLED)
	KECCAK_F
#else
	KECCAK_F_LOOP
#endif
	ret

#ifndef KERNEL_NAME
#define KERNEL_NAME	KT_FN(avx512vl_x4)
#endif
	FUNCTION KERNEL_NAME

	KECCAK_RODATA
.LROT8:		.byte 7, 0, 1, 2, 3, 4, 5, 6, 15, 8, 9, 10, 11, 12, 13, 14
		.byte 7, 0, 1, 2, 3, 4, 5, 6, 15, 8, 9, 10, 11, 12, 13, 14
.LROT56:	.byte 1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 14, 15, 8
		.byte 1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 14, 15, 8
.LODD:		.word 0xA

#if defined(__ELF__)
.section .note.GNU-stack,"",@progbits
#endif
#endif
