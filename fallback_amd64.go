//go:build amd64 && !(cgo && (linux || windows))

package keccaktree

import "github.com/klauspost/cpuid/v2"

// keccak256X1 is the x86_x1 kernel in Go assembly (keccak256_x1_amd64.s,
// generated from src/keccak256_x86_x1.S): one node at a time in the general
// registers, with BMI1 andn and BMI2 rorx.
//
//go:noescape
func keccak256X1(output *byte, input *byte, count uint64)

// keccak320X1 is its keccak320 twin (keccak320_x1_amd64.s, generated from
// src/keccak320_x86_x1.S): 80-byte nodes, 40-byte digests, for the domain
// byte Keccak320Domain and the rate Keccak320Rate.
//
//go:noescape
func keccak320X1(output *byte, input *byte, count uint64)

// Builds that do not link the C library (CGO_ENABLED=0, or an amd64
// platform without a prebuilt library) cannot call its kernels. Where the
// CPU has BMI1 and BMI2 they use the single-node kernel instead of the
// pure-Go code: 140 against 207 ns per node on Raptor Cove, 204 against
// 340 on Gracemont. The batch kernels (68 and 136 ns) need the library.
var hasBMI = cpuid.CPU.Supports(cpuid.BMI1, cpuid.BMI2)

func init() {
	supportedCPU = hasBMI
	keccaktreeHash = keccak256X1
	keccaktreeHash320 = keccak320X1
}
