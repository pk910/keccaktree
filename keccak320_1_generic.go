package keccaktree

import (
	"encoding/binary"
	"math/bits"
)

// Keccak320Domain is the domain byte of the keccak320 sponge, the byte
// absorbed after the data: 0x1f, SHAKE's. With Keccak320Rate 136 a
// keccak320 digest is SHAKE256 of the 80 input bytes with 40 bytes of
// output. 0x01 is the padding of keccak256 instead (at rate 136 the first
// 32 bytes of the digest are then the keccak256 digest of the same input).
// The prebuilt libraries are built with the same value (KT320_DS in
// src/keccak_variant.h, checked by TestKeccak320ParametersMatchC).
const Keccak320Domain = 0x1f

// Keccak320Rate is the rate in bytes of the keccak320 sponge: 136, the
// sponge of SHAKE256 and keccak256, or 120 (capacity 640). The prebuilt
// libraries are built with the same value (KT320_RATE in
// src/keccak_variant.h, checked by TestKeccak320ParametersMatchC).
const Keccak320Rate = 136

// keccak320PadLane is the lane the final padding bit (0x80 in the last byte
// of the rate) goes to.
const keccak320PadLane = Keccak320Rate/8 - 1

// Pure-Go keccak320 over 80-byte nodes, used when no assembly kernel is
// available (other platforms, CGO_ENABLED=0): keccak256_1_generic with ten
// input lanes, Keccak320Domain in lane 10, the final padding bit in lane
// keccak320PadLane and all of row 0 squeezed. Round 0 is the full round
// here (the compiler folds the constant lanes), the rest is the same code:
// rounds 1..22 as a loop over a two-round body, round 23 for row 0 only,
// lanes 1, 2, 8, 12, 17 and 20 kept inverted. This file is generated-style
// code: keep the structure when editing.

// keccak320_1_generic computes digests[i] = keccak320(chunks[2i] || chunks[2i+1]).
func keccak320_1_generic(digests [][40]byte, chunks [][40]byte) {
	for i := 0; i+1 < len(chunks); i += 2 {
		l, r := &chunks[i], &chunks[i+1]
		var A0, A1, A2, A3, A4, A5, A6, A7, A8, A9, A10, A11, A12, A13, A14, A15, A16, A17, A18, A19, A20, A21, A22, A23, A24 uint64
		var E0, E1, E2, E3, E4, E5, E6, E7, E8, E9, E10, E11, E12, E13, E14, E15, E16, E17, E18, E19, E20, E21, E22, E23, E24 uint64
		var B0, B1, B2, B3, B4, C0, C1, C2, C3, C4, D0, D1, D2, D3, D4, N1, N2, N3, N4 uint64

		// absorb; lanes 1, 2, 8, 12, 17 and 20 inverted (complement mask)
		A0 = binary.LittleEndian.Uint64(l[0:8])
		A1 = ^binary.LittleEndian.Uint64(l[8:16])
		A2 = ^binary.LittleEndian.Uint64(l[16:24])
		A3 = binary.LittleEndian.Uint64(l[24:32])
		A4 = binary.LittleEndian.Uint64(l[32:40])
		A5 = binary.LittleEndian.Uint64(r[0:8])
		A6 = binary.LittleEndian.Uint64(r[8:16])
		A7 = binary.LittleEndian.Uint64(r[16:24])
		A8 = ^binary.LittleEndian.Uint64(r[24:32])
		A9 = binary.LittleEndian.Uint64(r[32:40])
		A10 = Keccak320Domain
		A12, A17, A20 = ^uint64(0), ^uint64(0), ^uint64(0)
		if keccak320PadLane == 16 {
			A16 = 0x8000000000000000
		} else {
			A14 = 0x8000000000000000
		}

		// round 0
		C0 = A0 ^ A5 ^ A10 ^ A15 ^ A20
		C1 = A1 ^ A6 ^ A11 ^ A16 ^ A21
		C2 = A2 ^ A7 ^ A12 ^ A17 ^ A22
		C3 = A3 ^ A8 ^ A13 ^ A18 ^ A23
		C4 = A4 ^ A9 ^ A14 ^ A19 ^ A24
		D0 = C4 ^ bits.RotateLeft64(C1, 1)
		D1 = C0 ^ bits.RotateLeft64(C2, 1)
		D2 = C1 ^ bits.RotateLeft64(C3, 1)
		D3 = C2 ^ bits.RotateLeft64(C4, 1)
		D4 = C3 ^ bits.RotateLeft64(C0, 1)
		B0 = A0 ^ D0
		B1 = bits.RotateLeft64(A6^D1, 44)
		B2 = bits.RotateLeft64(A12^D2, 43)
		B3 = bits.RotateLeft64(A18^D3, 21)
		B4 = bits.RotateLeft64(A24^D4, 14)
		N2 = ^B2
		E0 = B0 ^ (B1 | B2) ^ keccakRC[0]
		E1 = B1 ^ (N2 | B3)
		E2 = B2 ^ (B3 & B4)
		E3 = B3 ^ (B4 | B0)
		E4 = B4 ^ (B0 & B1)
		B0 = bits.RotateLeft64(A3^D3, 28)
		B1 = bits.RotateLeft64(A9^D4, 20)
		B2 = bits.RotateLeft64(A10^D0, 3)
		B3 = bits.RotateLeft64(A16^D1, 45)
		B4 = bits.RotateLeft64(A22^D2, 61)
		N4 = ^B4
		E5 = B0 ^ (B1 | B2)
		E6 = B1 ^ (B2 & B3)
		E7 = B2 ^ (B3 | N4)
		E8 = B3 ^ (B4 | B0)
		E9 = B4 ^ (B0 & B1)
		B0 = bits.RotateLeft64(A1^D1, 1)
		B1 = bits.RotateLeft64(A7^D2, 6)
		B2 = bits.RotateLeft64(A13^D3, 25)
		B3 = bits.RotateLeft64(A19^D4, 8)
		B4 = bits.RotateLeft64(A20^D0, 18)
		N3 = ^B3
		E10 = B0 ^ (B1 | B2)
		E11 = B1 ^ (B2 & B3)
		E12 = B2 ^ (N3 & B4)
		E13 = N3 ^ (B4 | B0)
		E14 = B4 ^ (B0 & B1)
		B0 = bits.RotateLeft64(A4^D4, 27)
		B1 = bits.RotateLeft64(A5^D0, 36)
		B2 = bits.RotateLeft64(A11^D1, 10)
		B3 = bits.RotateLeft64(A17^D2, 15)
		B4 = bits.RotateLeft64(A23^D3, 56)
		N3 = ^B3
		E15 = B0 ^ (B1 & B2)
		E16 = B1 ^ (B2 | B3)
		E17 = B2 ^ (N3 | B4)
		E18 = N3 ^ (B4 & B0)
		E19 = B4 ^ (B0 | B1)
		B0 = bits.RotateLeft64(A2^D2, 62)
		B1 = bits.RotateLeft64(A8^D3, 55)
		B2 = bits.RotateLeft64(A14^D4, 39)
		B3 = bits.RotateLeft64(A15^D0, 41)
		B4 = bits.RotateLeft64(A21^D1, 2)
		N1 = ^B1
		E20 = B0 ^ (N1 & B2)
		E21 = N1 ^ (B2 | B3)
		E22 = B2 ^ (B3 & B4)
		E23 = B3 ^ (B4 | B0)
		E24 = B4 ^ (B0 & B1)

		// rounds 1..22
		for rc := 1; rc < 23; rc += 2 {
			C0 = E0 ^ E5 ^ E10 ^ E15 ^ E20
			C1 = E1 ^ E6 ^ E11 ^ E16 ^ E21
			C2 = E2 ^ E7 ^ E12 ^ E17 ^ E22
			C3 = E3 ^ E8 ^ E13 ^ E18 ^ E23
			C4 = E4 ^ E9 ^ E14 ^ E19 ^ E24
			D0 = C4 ^ bits.RotateLeft64(C1, 1)
			D1 = C0 ^ bits.RotateLeft64(C2, 1)
			D2 = C1 ^ bits.RotateLeft64(C3, 1)
			D3 = C2 ^ bits.RotateLeft64(C4, 1)
			D4 = C3 ^ bits.RotateLeft64(C0, 1)
			B0 = E0 ^ D0
			B1 = bits.RotateLeft64(E6^D1, 44)
			B2 = bits.RotateLeft64(E12^D2, 43)
			B3 = bits.RotateLeft64(E18^D3, 21)
			B4 = bits.RotateLeft64(E24^D4, 14)
			N2 = ^B2
			A0 = B0 ^ (B1 | B2) ^ keccakRC[rc]
			A1 = B1 ^ (N2 | B3)
			A2 = B2 ^ (B3 & B4)
			A3 = B3 ^ (B4 | B0)
			A4 = B4 ^ (B0 & B1)
			B0 = bits.RotateLeft64(E3^D3, 28)
			B1 = bits.RotateLeft64(E9^D4, 20)
			B2 = bits.RotateLeft64(E10^D0, 3)
			B3 = bits.RotateLeft64(E16^D1, 45)
			B4 = bits.RotateLeft64(E22^D2, 61)
			N4 = ^B4
			A5 = B0 ^ (B1 | B2)
			A6 = B1 ^ (B2 & B3)
			A7 = B2 ^ (B3 | N4)
			A8 = B3 ^ (B4 | B0)
			A9 = B4 ^ (B0 & B1)
			B0 = bits.RotateLeft64(E1^D1, 1)
			B1 = bits.RotateLeft64(E7^D2, 6)
			B2 = bits.RotateLeft64(E13^D3, 25)
			B3 = bits.RotateLeft64(E19^D4, 8)
			B4 = bits.RotateLeft64(E20^D0, 18)
			N3 = ^B3
			A10 = B0 ^ (B1 | B2)
			A11 = B1 ^ (B2 & B3)
			A12 = B2 ^ (N3 & B4)
			A13 = N3 ^ (B4 | B0)
			A14 = B4 ^ (B0 & B1)
			B0 = bits.RotateLeft64(E4^D4, 27)
			B1 = bits.RotateLeft64(E5^D0, 36)
			B2 = bits.RotateLeft64(E11^D1, 10)
			B3 = bits.RotateLeft64(E17^D2, 15)
			B4 = bits.RotateLeft64(E23^D3, 56)
			N3 = ^B3
			A15 = B0 ^ (B1 & B2)
			A16 = B1 ^ (B2 | B3)
			A17 = B2 ^ (N3 | B4)
			A18 = N3 ^ (B4 & B0)
			A19 = B4 ^ (B0 | B1)
			B0 = bits.RotateLeft64(E2^D2, 62)
			B1 = bits.RotateLeft64(E8^D3, 55)
			B2 = bits.RotateLeft64(E14^D4, 39)
			B3 = bits.RotateLeft64(E15^D0, 41)
			B4 = bits.RotateLeft64(E21^D1, 2)
			N1 = ^B1
			A20 = B0 ^ (N1 & B2)
			A21 = N1 ^ (B2 | B3)
			A22 = B2 ^ (B3 & B4)
			A23 = B3 ^ (B4 | B0)
			A24 = B4 ^ (B0 & B1)
			C0 = A0 ^ A5 ^ A10 ^ A15 ^ A20
			C1 = A1 ^ A6 ^ A11 ^ A16 ^ A21
			C2 = A2 ^ A7 ^ A12 ^ A17 ^ A22
			C3 = A3 ^ A8 ^ A13 ^ A18 ^ A23
			C4 = A4 ^ A9 ^ A14 ^ A19 ^ A24
			D0 = C4 ^ bits.RotateLeft64(C1, 1)
			D1 = C0 ^ bits.RotateLeft64(C2, 1)
			D2 = C1 ^ bits.RotateLeft64(C3, 1)
			D3 = C2 ^ bits.RotateLeft64(C4, 1)
			D4 = C3 ^ bits.RotateLeft64(C0, 1)
			B0 = A0 ^ D0
			B1 = bits.RotateLeft64(A6^D1, 44)
			B2 = bits.RotateLeft64(A12^D2, 43)
			B3 = bits.RotateLeft64(A18^D3, 21)
			B4 = bits.RotateLeft64(A24^D4, 14)
			N2 = ^B2
			E0 = B0 ^ (B1 | B2) ^ keccakRC[rc+1]
			E1 = B1 ^ (N2 | B3)
			E2 = B2 ^ (B3 & B4)
			E3 = B3 ^ (B4 | B0)
			E4 = B4 ^ (B0 & B1)
			B0 = bits.RotateLeft64(A3^D3, 28)
			B1 = bits.RotateLeft64(A9^D4, 20)
			B2 = bits.RotateLeft64(A10^D0, 3)
			B3 = bits.RotateLeft64(A16^D1, 45)
			B4 = bits.RotateLeft64(A22^D2, 61)
			N4 = ^B4
			E5 = B0 ^ (B1 | B2)
			E6 = B1 ^ (B2 & B3)
			E7 = B2 ^ (B3 | N4)
			E8 = B3 ^ (B4 | B0)
			E9 = B4 ^ (B0 & B1)
			B0 = bits.RotateLeft64(A1^D1, 1)
			B1 = bits.RotateLeft64(A7^D2, 6)
			B2 = bits.RotateLeft64(A13^D3, 25)
			B3 = bits.RotateLeft64(A19^D4, 8)
			B4 = bits.RotateLeft64(A20^D0, 18)
			N3 = ^B3
			E10 = B0 ^ (B1 | B2)
			E11 = B1 ^ (B2 & B3)
			E12 = B2 ^ (N3 & B4)
			E13 = N3 ^ (B4 | B0)
			E14 = B4 ^ (B0 & B1)
			B0 = bits.RotateLeft64(A4^D4, 27)
			B1 = bits.RotateLeft64(A5^D0, 36)
			B2 = bits.RotateLeft64(A11^D1, 10)
			B3 = bits.RotateLeft64(A17^D2, 15)
			B4 = bits.RotateLeft64(A23^D3, 56)
			N3 = ^B3
			E15 = B0 ^ (B1 & B2)
			E16 = B1 ^ (B2 | B3)
			E17 = B2 ^ (N3 | B4)
			E18 = N3 ^ (B4 & B0)
			E19 = B4 ^ (B0 | B1)
			B0 = bits.RotateLeft64(A2^D2, 62)
			B1 = bits.RotateLeft64(A8^D3, 55)
			B2 = bits.RotateLeft64(A14^D4, 39)
			B3 = bits.RotateLeft64(A15^D0, 41)
			B4 = bits.RotateLeft64(A21^D1, 2)
			N1 = ^B1
			E20 = B0 ^ (N1 & B2)
			E21 = N1 ^ (B2 | B3)
			E22 = B2 ^ (B3 & B4)
			E23 = B3 ^ (B4 | B0)
			E24 = B4 ^ (B0 & B1)
		}

		// round 23: only row 0 is squeezed
		C0 = E0 ^ E5 ^ E10 ^ E15 ^ E20
		C1 = E1 ^ E6 ^ E11 ^ E16 ^ E21
		C2 = E2 ^ E7 ^ E12 ^ E17 ^ E22
		C3 = E3 ^ E8 ^ E13 ^ E18 ^ E23
		C4 = E4 ^ E9 ^ E14 ^ E19 ^ E24
		D0 = C4 ^ bits.RotateLeft64(C1, 1)
		D1 = C0 ^ bits.RotateLeft64(C2, 1)
		D2 = C1 ^ bits.RotateLeft64(C3, 1)
		D3 = C2 ^ bits.RotateLeft64(C4, 1)
		D4 = C3 ^ bits.RotateLeft64(C0, 1)
		B0 = E0 ^ D0
		B1 = bits.RotateLeft64(E6^D1, 44)
		B2 = bits.RotateLeft64(E12^D2, 43)
		B3 = bits.RotateLeft64(E18^D3, 21)
		B4 = bits.RotateLeft64(E24^D4, 14)
		N2 = ^B2
		A0 = B0 ^ (B1 | B2) ^ 0x8000000080008008
		A1 = B1 ^ (N2 | B3)
		A2 = B2 ^ (B3 & B4)
		A3 = B3 ^ (B4 | B0)
		A4 = B4 ^ (B0 & B1)

		d := &digests[i/2]
		binary.LittleEndian.PutUint64(d[0:8], A0)
		binary.LittleEndian.PutUint64(d[8:16], ^A1)
		binary.LittleEndian.PutUint64(d[16:24], ^A2)
		binary.LittleEndian.PutUint64(d[24:32], A3)
		binary.LittleEndian.PutUint64(d[32:40], A4)
	}
}
