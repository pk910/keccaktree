//go:build cgo && linux && arm64

#include "textflag.h"

// func readMIDR() uint64
TEXT ·readMIDR(SB), NOSPLIT, $0-8
	MRS  MIDR_EL1, R0
	MOVD R0, ret+0(FP)
	RET
