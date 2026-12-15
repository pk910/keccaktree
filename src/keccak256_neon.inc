/*
 * Shared by the AArch64 vector kernels keccak256_sha3_x2.S (FEAT_SHA3,
 * rounds in keccak256_sha3.inc), keccak256_neon_x2.S (ARMv8.0 Advanced
 * SIMD, rounds in that file) and keccak256_sha3_x3.S: Keccak-f[1600] on two
 * nodes, one per 64-bit lane of the vector registers.
 *
 * The 25 lanes stay in registers for the whole permutation. Instead of the
 * pi moves, every round takes the register of each lane as an argument
 * (the ROUND lines in the kernels): chi writes two lanes into the free pair
 * and the rest over their inputs, and the next round's line names the new
 * places. Theta keeps D[0..4] in v25..v29; C[0..4] use them and the free
 * pair p, q before D exists:
 *
 *   C0 C1 C2 C3 C4  in  v26 v27 v28 v29 p
 *   D0 = C4 ^ rotl(C1)  -> v25        D2 = C1 ^ rotl(C3)  -> v27
 *   D4 = C3 ^ rotl(C0)  -> v29        D1 = C0 ^ rotl(C2)  -> v26
 *   D3 = C2 ^ rotl(C4)  -> v28        free: p, q
 *
 * The including file defines PARITY c, a0..a4 (c = a0 ^ .. ^ a4) and
 * THETA_D d, c1, c2, t (d = c1 ^ rotl(c2, 1), t scratch). All macro
 * arguments are register numbers.
 *
 * Round 0 only has lanes 0..7 (input), 8 (0x01) and 16 (0x80..0) non-zero,
 * so its parities are 3 instructions and the zero lanes just rotate D.
 * Round 23 computes only the four output lanes.
 */
#define D0 25
#define D1 26
#define D2 27
#define D3 28
#define D4 29

#define ARGS a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, p, q
#define PASS \a0, \a1, \a2, \a3, \a4, \a5, \a6, \a7, \a8, \a9, \a10, \a11, \a12, \a13, \a14, \a15, \a16, \a17, \a18, \a19, \a20, \a21, \a22, \a23, \a24, \p, \q

/* theta: D0..D4 from the state in a0..a24; p, q free */
.macro THETA ARGS
	PARITY		D1, \a0, \a5, \a10, \a15, \a20
	PARITY		D2, \a1, \a6, \a11, \a16, \a21
	PARITY		D3, \a2, \a7, \a12, \a17, \a22
	PARITY		D4, \a3, \a8, \a13, \a18, \a23
	PARITY		\p, \a4, \a9, \a14, \a19, \a24
	THETA_D		D0, \p, D2, \q
	THETA_D		D2, D2, D4, \q
	THETA_D		D4, D4, D1, \q
	THETA_D		D1, D1, D3, \q
	THETA_D		D3, D3, \p, \q
.endm

/* a0 ^= RC[r], loaded into the free register t */
.macro IOTA a0, r, t
	ldr		q\t, .LRC + 16*\r
	eor		v\a0\().16b, v\a0\().16b, v\t\().16b
.endm

#ifdef KT320
/* keccak320: the ten input words of two nodes zipped into the registers of
 * lanes 0..9, KT_DS into lane 10's, 0x80..0 into lane KT_PAD_LANE's and
 * zero into the rest, for a full first round. l0..l24 are the registers
 * the first round of the including rounds file takes the lanes in (its
 * LOAD_X2 passes them); the nodes are loaded through those of lanes
 * 10..19. */
.macro LOAD_X2_320 in0, in1, l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24
	ldp		q\l10, q\l11, [\in0]
	ldp		q\l12, q\l13, [\in0, #32]
	ldr		q\l14, [\in0, #64]
	ldp		q\l15, q\l16, [\in1]
	ldp		q\l17, q\l18, [\in1, #32]
	ldr		q\l19, [\in1, #64]
	zip1		v\l0\().2d, v\l10\().2d, v\l15\().2d
	zip2		v\l1\().2d, v\l10\().2d, v\l15\().2d
	zip1		v\l2\().2d, v\l11\().2d, v\l16\().2d
	zip2		v\l3\().2d, v\l11\().2d, v\l16\().2d
	zip1		v\l4\().2d, v\l12\().2d, v\l17\().2d
	zip2		v\l5\().2d, v\l12\().2d, v\l17\().2d
	zip1		v\l6\().2d, v\l13\().2d, v\l18\().2d
	zip2		v\l7\().2d, v\l13\().2d, v\l18\().2d
	zip1		v\l8\().2d, v\l14\().2d, v\l19\().2d
	zip2		v\l9\().2d, v\l14\().2d, v\l19\().2d
	ldr		q\l10, .LKDS
	movi		v\l11\().2d, #0
	movi		v\l12\().2d, #0
	movi		v\l13\().2d, #0
	movi		v\l15\().2d, #0
	movi		v\l17\().2d, #0
	movi		v\l18\().2d, #0
	movi		v\l19\().2d, #0
	movi		v\l20\().2d, #0
	movi		v\l21\().2d, #0
	movi		v\l22\().2d, #0
	movi		v\l23\().2d, #0
	movi		v\l24\().2d, #0
#if KT_PAD_LANE == 16
	movi		v\l14\().2d, #0
	ldr		q\l16, .LK63
#else
	ldr		q\l14, .LK63
	movi		v\l16\().2d, #0
#endif
.endm
#else
/* The input words of two nodes, loaded as q8..q15, zipped into v0..v7. */
.macro LOAD_X2 in0, in1
	ldp		q8, q9, [\in0]
	ldp		q10, q11, [\in0, #32]
	ldp		q12, q13, [\in1]
	ldp		q14, q15, [\in1, #32]
	zip1		v0.2d, v8.2d, v12.2d
	zip2		v1.2d, v8.2d, v12.2d
	zip1		v2.2d, v9.2d, v13.2d
	zip2		v3.2d, v9.2d, v13.2d
	zip1		v4.2d, v10.2d, v14.2d
	zip2		v5.2d, v10.2d, v14.2d
	zip1		v6.2d, v11.2d, v15.2d
	zip2		v7.2d, v11.2d, v15.2d
	ldr		q8, .LK1
	ldr		q16, .LK63
.endm
#endif

/* void name(unsigned char *output, const unsigned char *input,
 *           uint64_t count)
 * Full pairs in a loop; a single remaining node is hashed alongside a copy
 * of itself, with the copy's digest going to the stack (sp + 64; sp + 96
 * is a 16-byte scratch slot for the kernel). PERMUTATION is round 0 .. 23
 * on v0..v7 (+ the padding lanes), leaving the digests in v25..v28.
 * keccak320: the fifth digest word of both nodes is in v24, the scratch
 * digest takes 40 bytes and the kernel's slot is at sp + 112. */
#ifdef KT320
#define X2_FRAME	128
#else
#define X2_FRAME	112
#endif
.macro X2_FUNCTION name
	FUNCTION \name
	stp		d8, d9, [sp, #-X2_FRAME]!
	stp		d10, d11, [sp, #16]
	stp		d12, d13, [sp, #32]
	stp		d14, d15, [sp, #48]
	cbz		x2, 2f
1:
	add		x3, x1, #KT_NODE_IN		/* second node, or the first again */
	add		x4, x0, #KT_NODE_OUT		/* its digest, or the scratch slot */
	add		x5, sp, #64
	cmp		x2, #2
	csel		x3, x3, x1, hs
	csel		x4, x4, x5, hs
	LOAD_X2		x1, x3
	PERMUTATION
	stp		q25, q26, [x0]
	stp		q27, q28, [x4]
#ifdef KT320
	str		d24, [x0, #32]
	add		x4, x4, #32
	st1		{v24.d}[1], [x4]
#endif
	add		x0, x0, #2*KT_NODE_OUT
	add		x1, x1, #2*KT_NODE_IN
	subs		x2, x2, #2
	b.gt		1b
2:
	ldp		d10, d11, [sp, #16]
	ldp		d12, d13, [sp, #32]
	ldp		d14, d15, [sp, #48]
	ldp		d8, d9, [sp], #X2_FRAME
	ret
	END_FUNCTION \name

	KECCAK_RC
.endm
