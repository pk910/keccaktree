//go:build cgo && linux && amd64

// The C kernels run on this frame's 8192 bytes of stack. SP is moved to the
// top of the frame and 32-byte aligned. Deepest kernel: avx2_x10, 5824
// bytes of frame (sub rsp, 0x16c0) plus the pushed rbp/rbx/r12..r15 (48),
// the return address (8), up to 63 bytes of 64-byte alignment and the
// batch call (8): 5951 bytes at most; the tails (x10 -> x8 -> x4 ->
// avx2_x2 / x86_x1) are jumps after the frame is torn down, so they do
// not add up. The keccak320 twins need a little more: avx2_x10 6128 bytes
// of frame, 6255 in all.
//
// Kernel ids, as in select_amd64.go (kernelAVX2X8 is the default).
#define KERNEL_AVX2_X4     1
#define KERNEL_AVX2_X5     2
#define KERNEL_AVX2_X9     3
#define KERNEL_AVX2_X10    4
#define KERNEL_X86_X1      5
#define KERNEL_AVX512VL_X4 6
#define KERNEL_AVX512_X8   7
#define KERNEL_AVX2_X6     8
#define KERNEL_AVX512_X9   9
#define KERNEL_AVX512_X8D  10
#define KERNEL_AVX512_X9D  11
#define KERNEL_AVX512VL_X4D 12
#define KERNEL_AVX2_HYBRID 13

TEXT ·KeccaktreeHash(SB), 0, $8192-24
	MOVQ output+0(FP), DI
	MOVQ input+8(FP), SI
	MOVQ count+16(FP), DX

	MOVQ SP, BX
	ADDQ $8192, SP
	ANDQ $~31, SP

	MOVBLZX ·kernel(SB), AX
	CMPB AX, $KERNEL_AVX2_HYBRID
	JE   avx2hybrid
	CMPB AX, $KERNEL_AVX2_X10
	JE   avx2x10
	CMPB AX, $KERNEL_AVX2_X9
	JE   avx2x9
	CMPB AX, $KERNEL_AVX2_X5
	JE   avx2x5
	CMPB AX, $KERNEL_AVX2_X6
	JE   avx2x6
	CMPB AX, $KERNEL_AVX2_X4
	JE   avx2x4
	CMPB AX, $KERNEL_X86_X1
	JE   x86x1
	CMPB AX, $KERNEL_AVX512_X9
	JE   avx512x9
	CMPB AX, $KERNEL_AVX512_X8D
	JE   avx512x8d
	CMPB AX, $KERNEL_AVX512_X9D
	JE   avx512x9d
	CMPB AX, $KERNEL_AVX512VL_X4D
	JE   avx512vlx4d
	CMPB AX, $KERNEL_AVX512_X8
	JE   avx512x8
	CMPB AX, $KERNEL_AVX512VL_X4
	JE   avx512vlx4
	CALL keccaktree_keccak256_avx2_x8(SB)
	JMP  epilog

// picks avx2_x8 or avx2_x6 from the core the call is on and jumps there:
// three pushes on the first call per CPU, otherwise no stack of its own
avx2hybrid:
	CALL keccaktree_keccak256_avx2_hybrid(SB)
	JMP  epilog

avx2x10:
	CALL keccaktree_keccak256_avx2_x10(SB)
	JMP  epilog

avx2x9:
	CALL keccaktree_keccak256_avx2_x9(SB)
	JMP  epilog

avx2x5:
	CALL keccaktree_keccak256_avx2_x5(SB)
	JMP  epilog

avx2x6:
	CALL keccaktree_keccak256_avx2_x6(SB)
	JMP  epilog

avx2x4:
	CALL keccaktree_keccak256_avx2_x4(SB)
	JMP  epilog

x86x1:
	CALL keccaktree_keccak256_x86_x1(SB)
	JMP  epilog

avx512x9:
	CALL keccaktree_keccak256_avx512_x9(SB)
	JMP  epilog

avx512x8d:
	CALL keccaktree_keccak256_avx512_x8d(SB)
	JMP  epilog

avx512x9d:
	CALL keccaktree_keccak256_avx512_x9d(SB)
	JMP  epilog

avx512vlx4d:
	CALL keccaktree_keccak256_avx512vl_x4d(SB)
	JMP  epilog

avx512x8:
	CALL keccaktree_keccak256_avx512_x8(SB)
	JMP  epilog

avx512vlx4:
	CALL keccaktree_keccak256_avx512vl_x4(SB)

epilog:
	MOVQ BX, SP
	RET

// KeccaktreeHash320: the same dispatch to the keccak320 twins of the
// kernels (80-byte nodes, 40-byte digests), on the same frame.
TEXT ·KeccaktreeHash320(SB), 0, $8192-24
	MOVQ output+0(FP), DI
	MOVQ input+8(FP), SI
	MOVQ count+16(FP), DX

	MOVQ SP, BX
	ADDQ $8192, SP
	ANDQ $~31, SP

	MOVBLZX ·kernel(SB), AX
	CMPB AX, $KERNEL_AVX2_HYBRID
	JE   avx2hybrid
	CMPB AX, $KERNEL_AVX2_X10
	JE   avx2x10
	CMPB AX, $KERNEL_AVX2_X9
	JE   avx2x9
	CMPB AX, $KERNEL_AVX2_X5
	JE   avx2x5
	CMPB AX, $KERNEL_AVX2_X6
	JE   avx2x6
	CMPB AX, $KERNEL_AVX2_X4
	JE   avx2x4
	CMPB AX, $KERNEL_X86_X1
	JE   x86x1
	CMPB AX, $KERNEL_AVX512_X9
	JE   avx512x9
	CMPB AX, $KERNEL_AVX512_X8D
	JE   avx512x8d
	CMPB AX, $KERNEL_AVX512_X9D
	JE   avx512x9d
	CMPB AX, $KERNEL_AVX512VL_X4D
	JE   avx512vlx4d
	CMPB AX, $KERNEL_AVX512_X8
	JE   avx512x8
	CMPB AX, $KERNEL_AVX512VL_X4
	JE   avx512vlx4
	CALL keccaktree_keccak320_avx2_x8(SB)
	JMP  epilog

// picks avx2_x8 or avx2_x6 from the core the call is on and jumps there:
// three pushes on the first call per CPU, otherwise no stack of its own
avx2hybrid:
	CALL keccaktree_keccak320_avx2_hybrid(SB)
	JMP  epilog

avx2x10:
	CALL keccaktree_keccak320_avx2_x10(SB)
	JMP  epilog

avx2x9:
	CALL keccaktree_keccak320_avx2_x9(SB)
	JMP  epilog

avx2x5:
	CALL keccaktree_keccak320_avx2_x5(SB)
	JMP  epilog

avx2x6:
	CALL keccaktree_keccak320_avx2_x6(SB)
	JMP  epilog

avx2x4:
	CALL keccaktree_keccak320_avx2_x4(SB)
	JMP  epilog

x86x1:
	CALL keccaktree_keccak320_x86_x1(SB)
	JMP  epilog

avx512x9:
	CALL keccaktree_keccak320_avx512_x9(SB)
	JMP  epilog

avx512x8d:
	CALL keccaktree_keccak320_avx512_x8d(SB)
	JMP  epilog

avx512x9d:
	CALL keccaktree_keccak320_avx512_x9d(SB)
	JMP  epilog

avx512vlx4d:
	CALL keccaktree_keccak320_avx512vl_x4d(SB)
	JMP  epilog

avx512x8:
	CALL keccaktree_keccak320_avx512_x8(SB)
	JMP  epilog

avx512vlx4:
	CALL keccaktree_keccak320_avx512vl_x4(SB)

epilog:
	MOVQ BX, SP
	RET
