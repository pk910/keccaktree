/*
 * keccak-f[1600] rounds for the AVX2 kernels: 4 nodes per batch, node j of
 * a batch in qword lane j of every ymm register.
 *
 * AVX2 has 16 ymm registers, too few for the 25-lane state, so the state
 * lives in two 25-lane buffers in memory and each round reads one and
 * writes the other. Registers hold D[0..4], one row of B, and the column
 * parities C[0..4], which chi accumulates as it stores the new state, so
 * theta never re-reads it:
 *
 *   theta:  D[x] = C[x-1] ^ rotl(C[x+1], 1)      20 ops
 *   rho/pi: B = rotl(A ^ D[x], r)                25 vpxor (memory operand)
 *                                                + 24 rotations (3 ops; 8 and
 *                                                56 are one vpshufb)
 *   chi:    A' = B[x] ^ (~B[x+1] & B[x+2])       25 vpandn + 25 vpxor
 *   iota:   A'[0] ^= RC                          1 vpxor
 *   parity: C' = A'[x,0]^..^A'[x,4]              20 vpxor
 *
 * Round 0 skips the 15 zero lanes and folds in the two padding constants;
 * round 23 computes only the 4 output lanes.
 *
 * A kernel can also alternate the rounds of two independent batches (ROUND
 * with a c argument): the parities of the batch that is not in flight stay
 * in memory (STORE_C after its round), and the round computes the other
 * batch's theta from them, into D0..D4, once its own rho is done, before its
 * last chi row. The next round then starts straight into rho while this
 * one's chi still runs, so the ports never wait for the parity chain.
 *
 * Registers: ymm0..15 and RCP (round constants, broadcast to 4 lanes).
 *
 * The lane macros end with VHOOK (argument: t for a theta D, r for a rho
 * lane, c for a chi lane), empty here; a kernel that interleaves other
 * work into the rounds (keccak256_avx2_x9.S) defines it first.
 */
#ifndef VHOOK_DEFINED
.macro VHOOK kind
.endm
#endif
#define LANE(base, i)	ymmword ptr [base + 32*(i)]

#define D0 ymm0
#define D1 ymm1
#define D2 ymm2
#define D3 ymm3
#define D4 ymm4
#define B0 ymm5
#define B1 ymm6
#define B2 ymm7
#define B3 ymm8
#define B4 ymm9
#define C0 ymm10
#define C1 ymm11
#define C2 ymm12
#define C3 ymm13
#define C4 ymm14
#define T  ymm15

/* rho rotation offsets per lane */
#define R1  1
#define R2  62
#define R3  28
#define R4  27
#define R5  36
#define R6  44
#define R7  6
#define R8  55
#define R9  20
#define R10 3
#define R11 10
#define R12 43
#define R13 25
#define R14 39
#define R15 41
#define R16 45
#define R17 15
#define R18 21
#define R19 8
#define R20 18
#define R21 2
#define R22 61
#define R23 56
#define R24 14

/* b = rotl(b, n) in place; t is a scratch register */
.macro ROL b, n, t
.if \n == 8
	vpshufb		\b, \b, ymmword ptr [rip + .LROT8]
.elseif \n == 56
	vpshufb		\b, \b, ymmword ptr [rip + .LROT56]
.elseif \n == 1
	vpsrlq		\t, \b, 63
	vpaddq		\b, \b, \b
	vpor		\b, \b, \t
.elseif \n
	vpsrlq		\t, \b, 64 - \n
	vpsllq		\b, \b, \n
	vpor		\b, \b, \t
.endif
.endm

/* d = c1 ^ rotl(c2, 1); t is a scratch register */
.macro THETA_D d, c1, c2, t
	vpaddq		\d, \c2, \c2
	vpsrlq		\t, \c2, 63
	vpor		\d, \d, \t
	vpxor		\d, \d, \c1
	VHOOK		t
.endm

/* the same with the parities in lanes i1 and i2 at c in memory (the base
 * expression c must not contain spaces). c2 is loaded first: a shift with
 * a memory operand would get an EVEX encoding from the assembler. */
.macro THETA_DM d, c, i1, i2, t
	vmovdqa		\d, LANE(\c, \i2)
	vpsrlq		\t, \d, 63
	vpaddq		\d, \d, \d
	vpor		\d, \d, \t
	vpxor		\d, \d, LANE(\c, \i1)
	VHOOK		t
.endm

/* theta: D0..D4 from the column parities C0..C4 in registers, or from the
 * 5 lanes at c in memory */
.macro THETA c
.ifb \c
	THETA_D		D0, C4, C1, T
	THETA_D		D1, C0, C2, T
	THETA_D		D2, C1, C3, T
	THETA_D		D3, C2, C4, T
	THETA_D		D4, C3, C0, T
.else
	THETA_DM	D0, \c, 4, 1, T
	THETA_DM	D1, \c, 0, 2, T
	THETA_DM	D2, \c, 1, 3, T
	THETA_DM	D3, \c, 2, 4, T
	THETA_DM	D4, \c, 3, 0, T
.endif
.endm

/* the parities C0..C4 to the 5 lanes at c */
.macro STORE_C c
	vmovdqa		LANE(\c, 0), C0
	vmovdqa		LANE(\c, 1), C1
	vmovdqa		LANE(\c, 2), C2
	vmovdqa		LANE(\c, 3), C3
	vmovdqa		LANE(\c, 4), C4
.endm

/* b = rotl(A[i] ^ d, rot) with A[i] from memory */
.macro THETA_RHO b, d, base, i, rot
	vpxor		\b, \d, LANE(\base, \i)
	ROL		\b, \rot, T
	VHOOK		r
.endm

/* out[x] = B[x] ^ (~B[x+1] & B[x+2]), stored to lane i of the state at
 * base and folded into the next round's parity c (row 0 starts it) */
.macro CHI c, b0, b1, b2, base, i, rc
.if \i < 5
	vpandn		\c, \b1, \b2
	vpxor		\c, \c, \b0
.if \i == 0
	vpxor		\c, \c, ymmword ptr [RCP + \rc]
.endif
	vmovdqa		LANE(\base, \i), \c
.else
	vpandn		T, \b1, \b2
	vpxor		T, T, \b0
	vmovdqa		LANE(\base, \i), T
	vpxor		\c, \c, T
.endif
	VHOOK		c
.endm

/* chi over the row in b0..b4 into row y of the state at out; iota on lane
 * 0 with the constant at [RCP + rc] if y = 0 */
.macro CHI_ROW_B out, y, rc, b0, b1, b2, b3, b4
	CHI		C0, \b0, \b1, \b2, \out, 5*\y + 0, \rc
	CHI		C1, \b1, \b2, \b3, \out, 5*\y + 1, 0
	CHI		C2, \b2, \b3, \b4, \out, 5*\y + 2, 0
	CHI		C3, \b3, \b4, \b0, \out, 5*\y + 3, 0
	CHI		C4, \b4, \b0, \b1, \out, 5*\y + 4, 0
.endm
.macro CHI_ROW out, y, rc=0
	CHI_ROW_B	\out, \y, \rc, B0, B1, B2, B3, B4
.endm

/* chi over the row in b0..b4 (as CHI_ROW_B) interleaved with the rho of
 * the next row from the state at in: lane x of the next row is register
 * x+2 of this row (nd, ni, nr = its D register, lane index, rotation),
 * which chi output x+2 has just released. Lanes 0 and 1 of the next row
 * get issued while this row's chi still runs, so their loads and
 * rotations overlap it instead of waiting at the start of the row. */
.macro CHI_RHO_ROW out, y, rc, b0, b1, b2, b3, b4, in, nd0, ni0, nr0, nd1, ni1, nr1, nd2, ni2, nr2, nd3, ni3, nr3, nd4, ni4, nr4
	CHI		C0, \b0, \b1, \b2, \out, 5*\y + 0, \rc
	CHI		C1, \b1, \b2, \b3, \out, 5*\y + 1, 0
	CHI		C2, \b2, \b3, \b4, \out, 5*\y + 2, 0
	THETA_RHO	\b2, \nd0, \in, \ni0, \nr0
	CHI		C3, \b3, \b4, \b0, \out, 5*\y + 3, 0
	THETA_RHO	\b3, \nd1, \in, \ni1, \nr1
	CHI		C4, \b4, \b0, \b1, \out, 5*\y + 4, 0
	THETA_RHO	\b4, \nd2, \in, \ni2, \nr2
	THETA_RHO	\b0, \nd3, \in, \ni3, \nr3
	THETA_RHO	\b1, \nd4, \in, \ni4, \nr4
.endm

/* one round from the state at in to out, iota constant at [RCP + rc];
 * parities in C0..C4 on entry and exit. Row y gathers B[x] from lane
 * ((x+3y)%5) + 5x (pi), so its D index is (x+3y)%5.
 *
 * Without c, theta comes first. With c, D0..D4 hold this round's theta on
 * entry and the round computes the theta of the parities at c (the other
 * batch's) into D0..D4 after its last rho, for the round that follows. */
.macro ROUND in, out, rc, c
.ifb \c
	THETA
.endif
	THETA_RHO	B0, D0, \in, 0,  0
	THETA_RHO	B1, D1, \in, 6,  R6
	THETA_RHO	B2, D2, \in, 12, R12
	THETA_RHO	B3, D3, \in, 18, R18
	THETA_RHO	B4, D4, \in, 24, R24
	CHI_ROW		\out, 0, \rc
	THETA_RHO	B0, D3, \in, 3,  R3
	THETA_RHO	B1, D4, \in, 9,  R9
	THETA_RHO	B2, D0, \in, 10, R10
	THETA_RHO	B3, D1, \in, 16, R16
	THETA_RHO	B4, D2, \in, 22, R22
	CHI_ROW		\out, 1
	THETA_RHO	B0, D1, \in, 1,  R1
	THETA_RHO	B1, D2, \in, 7,  R7
	THETA_RHO	B2, D3, \in, 13, R13
	THETA_RHO	B3, D4, \in, 19, R19
	THETA_RHO	B4, D0, \in, 20, R20
	CHI_ROW		\out, 2
	THETA_RHO	B0, D4, \in, 4,  R4
	THETA_RHO	B1, D0, \in, 5,  R5
	THETA_RHO	B2, D1, \in, 11, R11
	THETA_RHO	B3, D2, \in, 17, R17
	THETA_RHO	B4, D3, \in, 23, R23
	CHI_ROW		\out, 3
	THETA_RHO	B0, D2, \in, 2,  R2
	THETA_RHO	B1, D3, \in, 8,  R8
	THETA_RHO	B2, D4, \in, 14, R14
	THETA_RHO	B3, D0, \in, 15, R15
	THETA_RHO	B4, D1, \in, 21, R21
.ifnb \c
	THETA		\c
.endif
	CHI_ROW		\out, 4
.endm

/* the same round with theta first, software-pipelined across the rows
 * (CHI_RHO_ROW): the rho of row y+1 is issued inside the chi of row y as
 * its registers free up, so the B registers of row y+1 are those of row y
 * rotated by two, back to B0..B4 after the five rows. Used by the single-
 * batch kernel, where nothing else hides the start of a row behind the
 * chi of the one before. */
.macro ROUNDP in, out, rc
	THETA
	THETA_RHO	B0, D0, \in, 0,  0
	THETA_RHO	B1, D1, \in, 6,  R6
	THETA_RHO	B2, D2, \in, 12, R12
	THETA_RHO	B3, D3, \in, 18, R18
	THETA_RHO	B4, D4, \in, 24, R24
	CHI_RHO_ROW	\out, 0, \rc, B0, B1, B2, B3, B4, \in, D3, 3, R3, D4, 9, R9, D0, 10, R10, D1, 16, R16, D2, 22, R22
	CHI_RHO_ROW	\out, 1, 0, B2, B3, B4, B0, B1, \in, D1, 1, R1, D2, 7, R7, D3, 13, R13, D4, 19, R19, D0, 20, R20
	CHI_RHO_ROW	\out, 2, 0, B4, B0, B1, B2, B3, \in, D4, 4, R4, D0, 5, R5, D1, 11, R11, D2, 17, R17, D3, 23, R23
	CHI_RHO_ROW	\out, 3, 0, B1, B2, B3, B4, B0, \in, D2, 2, R2, D3, 8, R8, D4, 14, R14, D0, 15, R15, D1, 21, R21
	CHI_ROW_B	\out, 4, 0, B3, B4, B0, B1, B2
.endm

/* round 0 lanes: data lane from memory, zero lane (B = rotl(D)), and
 * padding lane (B = rotl(K ^ D)) */
.macro RHO_ZERO b, d, rot
	vmovdqa		\b, \d
	ROL		\b, \rot, T
	VHOOK		r
.endm
.macro RHO_PAD b, d, k, rot
	vpxor		\b, \d, ymmword ptr [rip + \k]
	ROL		\b, \rot, T
	VHOOK		r
.endm

/* two 4x4 qword transposes: ymm0..7 = word 0..7 of the 4 nodes at in;
 * keccak320: also words 8 and 9 in ymm8 and ymm9 */
.macro LOAD in
	vmovdqu		ymm8,  ymmword ptr [\in + 0*KT_NODE_IN]
	vmovdqu		ymm9,  ymmword ptr [\in + 1*KT_NODE_IN]
	vmovdqu		ymm10, ymmword ptr [\in + 2*KT_NODE_IN]
	vmovdqu		ymm11, ymmword ptr [\in + 3*KT_NODE_IN]
	vpunpcklqdq	ymm12, ymm8, ymm9
	vpunpckhqdq	ymm13, ymm8, ymm9
	vpunpcklqdq	ymm14, ymm10, ymm11
	vpunpckhqdq	ymm15, ymm10, ymm11
	vperm2i128	ymm0, ymm12, ymm14, 0x20
	vperm2i128	ymm2, ymm12, ymm14, 0x31
	vperm2i128	ymm1, ymm13, ymm15, 0x20
	vperm2i128	ymm3, ymm13, ymm15, 0x31
	vmovdqu		ymm8,  ymmword ptr [\in + 0*KT_NODE_IN + 32]
	vmovdqu		ymm9,  ymmword ptr [\in + 1*KT_NODE_IN + 32]
	vmovdqu		ymm10, ymmword ptr [\in + 2*KT_NODE_IN + 32]
	vmovdqu		ymm11, ymmword ptr [\in + 3*KT_NODE_IN + 32]
	vpunpcklqdq	ymm12, ymm8, ymm9
	vpunpckhqdq	ymm13, ymm8, ymm9
	vpunpcklqdq	ymm14, ymm10, ymm11
	vpunpckhqdq	ymm15, ymm10, ymm11
	vperm2i128	ymm4, ymm12, ymm14, 0x20
	vperm2i128	ymm6, ymm12, ymm14, 0x31
	vperm2i128	ymm5, ymm13, ymm15, 0x20
	vperm2i128	ymm7, ymm13, ymm15, 0x31
#ifdef KT320
	vmovdqu		xmm10, xmmword ptr [\in + 0*80 + 64]
	vmovdqu		xmm11, xmmword ptr [\in + 1*80 + 64]
	vinserti128	ymm10, ymm10, xmmword ptr [\in + 2*80 + 64], 1
	vinserti128	ymm11, ymm11, xmmword ptr [\in + 3*80 + 64], 1
	vpunpcklqdq	ymm8, ymm10, ymm11
	vpunpckhqdq	ymm9, ymm10, ymm11
#endif
.endm

#ifdef KT320
/* keccak320 round 0 from the data words in ymm0..9 (LOAD) to the state at
 * out: lanes 0..9 data, 10 = KT_DS, KT_PAD_LANE = 0x80..00, rest zero. The
 * whole state is written to data and the full round runs on it (the same
 * number of hooks as any round); the sparse round of keccak256 below saves
 * about a tenth of one round in 24. Parities in C0..C4 on exit. */
.macro ROUND0 data, out
.irp i, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9
	vmovdqa		LANE(\data, \i), ymm\i
.endr
	vmovdqa		T, ymmword ptr [rip + .LKDS]
	vmovdqa		LANE(\data, 10), T
	vpxor		C0, ymm0, ymm5
	vpxor		C0, C0, T
	vpxor		C1, ymm1, ymm6
	vpxor		C2, ymm2, ymm7
	vpxor		C3, ymm3, ymm8
	vpxor		C4, ymm4, ymm9
	vmovdqa		T, ymmword ptr [rip + .LK63]
	vmovdqa		LANE(\data, KT_PAD_LANE), T
.if KT_PAD_LANE == 16
	vpxor		C1, C1, T
.else
	vpxor		C4, C4, T
.endif
	vpxor		T, T, T
.irp i, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24
.if \i != KT_PAD_LANE
	vmovdqa		LANE(\data, \i), T
.endif
.endr
	ROUND		\data, \out, 0
.endm
#else
/* round 0 from the data words in ymm0..7 to the state at out: lanes 0..7
 * data, 8 = 0x01, 16 = 0x80..00, rest zero. The data lanes go to the state
 * at data for the row loads. Parities in C0..C4 on exit. */
.macro ROUND0 data, out
	vmovdqa		LANE(\data, 0), ymm0
	vmovdqa		LANE(\data, 1), ymm1
	vmovdqa		LANE(\data, 2), ymm2
	vmovdqa		LANE(\data, 3), ymm3
	vmovdqa		LANE(\data, 4), ymm4
	vmovdqa		LANE(\data, 5), ymm5
	vmovdqa		LANE(\data, 6), ymm6
	vmovdqa		LANE(\data, 7), ymm7
	vpxor		C0, ymm0, ymm5
	vpxor		C1, ymm1, ymm6
	vpxor		C1, C1, ymmword ptr [rip + .LK63]
	vpxor		C2, ymm2, ymm7
	vpxor		C3, ymm3, ymmword ptr [rip + .LK1]
	vmovdqa		C4, ymm4
	THETA
	THETA_RHO	B0, D0, \data, 0,  0
	THETA_RHO	B1, D1, \data, 6,  R6
	RHO_ZERO	B2, D2, R12
	RHO_ZERO	B3, D3, R18
	RHO_ZERO	B4, D4, R24
	CHI_ROW		\out, 0, 0
	THETA_RHO	B0, D3, \data, 3,  R3
	RHO_ZERO	B1, D4, R9
	RHO_ZERO	B2, D0, R10
	RHO_PAD		B3, D1, .LK63, R16
	RHO_ZERO	B4, D2, R22
	CHI_ROW		\out, 1
	THETA_RHO	B0, D1, \data, 1,  R1
	THETA_RHO	B1, D2, \data, 7,  R7
	RHO_ZERO	B2, D3, R13
	RHO_ZERO	B3, D4, R19
	RHO_ZERO	B4, D0, R20
	CHI_ROW		\out, 2
	THETA_RHO	B0, D4, \data, 4,  R4
	THETA_RHO	B1, D0, \data, 5,  R5
	RHO_ZERO	B2, D1, R11
	RHO_ZERO	B3, D2, R17
	RHO_ZERO	B4, D3, R23
	CHI_ROW		\out, 3
	THETA_RHO	B0, D2, \data, 2,  R2
	RHO_PAD		B1, D3, .LK1, R8
	RHO_ZERO	B2, D4, R14
	RHO_ZERO	B3, D0, R15
	RHO_ZERO	B4, D1, R21
	CHI_ROW		\out, 4
.endm
#endif

/* round 23 from the state at in, iota constant at [RCP + rc]: theta
 * (parities in C0..C4, at c in memory, or already in D0..D4 if c is "D"),
 * then row 0, x = 0..3 only, into C0..C3 (keccak320: x = 0..4, C0..C4) */
.macro ROUND23 in, rc, c
.ifb \c
	THETA
.else
.ifnc \c, D
	THETA		\c
.endif
.endif
	THETA_RHO	B0, D0, \in, 0,  0
	THETA_RHO	B1, D1, \in, 6,  R6
	THETA_RHO	B2, D2, \in, 12, R12
	THETA_RHO	B3, D3, \in, 18, R18
	THETA_RHO	B4, D4, \in, 24, R24
	vpandn		C0, B1, B2
	vpxor		C0, C0, B0
	vpxor		C0, C0, ymmword ptr [RCP + \rc]
	vpandn		C1, B2, B3
	vpxor		C1, C1, B1
	vpandn		C2, B3, B4
	vpxor		C2, C2, B2
	vpandn		C3, B4, B0
	vpxor		C3, C3, B3
#ifdef KT320
	vpandn		C4, B0, B1		/* keccak320: all of row 0 */
	vpxor		C4, C4, B4
#endif
.endm

/* digest words in C0..C3 -> 4 x 32 bytes at out (keccak320: C0..C4, 4 x
 * 40 bytes) */
.macro OUTPUT out
	vpunpcklqdq	B0, C0, C1		/* n0, n2: w0 w1 */
	vpunpckhqdq	B1, C0, C1		/* n1, n3: w0 w1 */
	vpunpcklqdq	B2, C2, C3		/* n0, n2: w2 w3 */
	vpunpckhqdq	B3, C2, C3		/* n1, n3: w2 w3 */
	vperm2i128	C0, B0, B2, 0x20
	vperm2i128	C1, B1, B3, 0x20
	vperm2i128	C2, B0, B2, 0x31
	vperm2i128	C3, B1, B3, 0x31
	vmovdqu		ymmword ptr [\out + 0*KT_NODE_OUT], C0
	vmovdqu		ymmword ptr [\out + 1*KT_NODE_OUT], C1
	vmovdqu		ymmword ptr [\out + 2*KT_NODE_OUT], C2
	vmovdqu		ymmword ptr [\out + 3*KT_NODE_OUT], C3
#ifdef KT320
	/* word 4 of the four digests, in C4 (ymm14) */
	vextracti128	xmm5, ymm14, 1
	vmovq		qword ptr [\out + 0*40 + 32], xmm14
	vpextrq		qword ptr [\out + 1*40 + 32], xmm14, 1
	vmovq		qword ptr [\out + 2*40 + 32], xmm5
	vpextrq		qword ptr [\out + 3*40 + 32], xmm5, 1
#endif
.endm

/* constants: round constants broadcast to 4 lanes, padding words, and the
 * vpshufb masks rotating each qword left by 8 and by 56 bits */
.macro AVX2_RODATA
#ifdef _WIN64
.section .rdata,"dr"
#else
.section .rodata
#endif
.p2align 5
.LRC4:
	.irp rc, 0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000, \
		 0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009, \
		 0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a, \
		 0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003, \
		 0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a, \
		 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008
	.quad \rc, \rc, \rc, \rc
	.endr
.LK1:	.quad 1, 1, 1, 1
#ifdef KT320
.LKDS:	.quad KT_DS, KT_DS, KT_DS, KT_DS
#endif
.LK63:	.quad 0x8000000000000000, 0x8000000000000000, 0x8000000000000000, 0x8000000000000000
.LROT8:	.byte 7, 0, 1, 2, 3, 4, 5, 6, 15, 8, 9, 10, 11, 12, 13, 14
	.byte 7, 0, 1, 2, 3, 4, 5, 6, 15, 8, 9, 10, 11, 12, 13, 14
.LROT56: .byte 1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 14, 15, 8
	.byte 1, 2, 3, 4, 5, 6, 7, 0, 9, 10, 11, 12, 13, 14, 15, 8
.endm
