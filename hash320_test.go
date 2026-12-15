package keccaktree

import (
	"bytes"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"fmt"
	"math/bits"
	"math/rand"
	"testing"

	"golang.org/x/crypto/sha3"
)

// keccak320 has no published vectors and no implementation in x/crypto, so
// the oracle is a textbook sponge written here, independent of the unrolled
// code under test: Keccak-f[1600] on a 25-lane array, any rate.

var refRho = [25]int{0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39,
	41, 45, 15, 21, 8, 18, 2, 61, 56, 14}

func refKeccakF(s *[25]uint64) {
	for r := 0; r < 24; r++ {
		var c, d [5]uint64
		var b [25]uint64

		for x := 0; x < 5; x++ {
			c[x] = s[x] ^ s[x+5] ^ s[x+10] ^ s[x+15] ^ s[x+20]
		}

		for x := 0; x < 5; x++ {
			d[x] = c[(x+4)%5] ^ bits.RotateLeft64(c[(x+1)%5], 1)
		}

		for x := 0; x < 5; x++ {
			for y := 0; y < 5; y++ {
				b[y+5*((2*x+3*y)%5)] = bits.RotateLeft64(s[x+5*y]^d[x], refRho[x+5*y])
			}
		}

		for x := 0; x < 5; x++ {
			for y := 0; y < 5; y++ {
				s[x+5*y] = b[x+5*y] ^ (^b[(x+1)%5+5*y] & b[(x+2)%5+5*y])
			}
		}

		s[0] ^= keccakRC[r]
	}
}

// refSponge absorbs data with the given domain byte (0x01 Keccak, 0x1f
// SHAKE) and the final 0x80 at the given rate and squeezes outLen bytes (at
// most the rate).
func refSponge(data []byte, domain byte, rate, outLen int) []byte {
	padded := append(append(make([]byte, 0, len(data)+rate), data...), domain)
	for len(padded)%rate != 0 {
		padded = append(padded, 0)
	}

	padded[len(padded)-1] ^= 0x80

	var s [25]uint64

	for off := 0; off < len(padded); off += rate {
		for i := 0; i < rate/8; i++ {
			s[i] ^= binary.LittleEndian.Uint64(padded[off+8*i:])
		}

		refKeccakF(&s)
	}

	out := make([]byte, 200)
	for i := range s {
		binary.LittleEndian.PutUint64(out[8*i:], s[i])
	}

	return out[:outLen]
}

func referenceParent320(left, right [40]byte) [40]byte {
	var out [40]byte

	copy(out[:], refSponge(append(append(make([]byte, 0, 80), left[:]...), right[:]...), Keccak320Domain, Keccak320Rate, 40))

	return out
}

// The reference sponge itself, against x/crypto where the two overlap
// (keccak256: domain 0x01, rate 136, 32 bytes out; SHAKE256: domain 0x1f,
// rate 136, 40 bytes out).
func TestReferenceSponge(t *testing.T) {
	for _, n := range []int{0, 1, 64, 80, 135, 136, 137, 300} {
		data := make([]byte, n)
		rand.New(rand.NewSource(int64(n))).Read(data)

		h := sha3.NewLegacyKeccak256()
		h.Write(data)

		if got, want := refSponge(data, 0x01, 136, 32), h.Sum(nil); !bytes.Equal(got, want) {
			t.Fatalf("len %d: reference sponge %x, x/crypto keccak256 %x", n, got, want)
		}

		shake := make([]byte, 40)
		sha3.ShakeSum256(shake, data)

		if got := refSponge(data, 0x1f, 136, 40); !bytes.Equal(got, shake) {
			t.Fatalf("len %d: reference sponge %x, x/crypto SHAKE256 %x", n, got, shake)
		}
	}
}

// Fixed vectors for the domain bytes and rates the library can be built
// with: Python's hashlib.shake_256 for SHAKE256 (0x1f, 136), a second
// independent implementation (Python) of the sponge for the others.
func TestHash320Vectors(t *testing.T) {
	seq := make([]byte, 80)
	for i := range seq {
		seq[i] = byte(i)
	}

	type parameters struct{ domain, rate int }

	want, ok := map[parameters][2]string{
		{0x1f, 136}: {
			"e23705e003f45d695b63c3e87ab8fdc8226b493e61c42df923cc0f03b553aaafeb3e73f6eebbc399",
			"c2a11a26513bc86d6251bb14da1e7dd654e1072daa0bc8f06eadc4e6bf0d5a50ca54790545b0f2f9",
		},
		{0x1f, 120}: {
			"a08406f30215e726cc297fb4daeef2651d050e8aeacdcb759ed2f7475bbf9b61e353aee5d1375d39",
			"6a3765e9e2eb2f95e8f8af45b7e748462fc1e985a285b24e874521b46bcfcb62506e98eab4076f9b",
		},
		{0x01, 136}: {
			"3a709301f7eafe917c7a06e209b077a9f3942799fb24b913407674a4c148589306c324ceb1e04988",
			"f0fe5c66fa31e6089ce5553a1bee59a71251a9801e1cbcd133353ce8079e085fc7f316c045df4e02",
		},
		{0x01, 120}: {
			"7c3ac5178c263028cfb80e9bbe4985c1f5add16fa1d5521ea73c73d5b75c701ae65009e5e1e077e9",
			"a6a2e13d3c03e00da3acfbc7471d39fe4d1d19f5067186cb16ad7a92305275e93e11714ee5772e67",
		},
	}[parameters{Keccak320Domain, Keccak320Rate}]
	if !ok {
		t.Fatalf("no vectors for domain %#02x, rate %d", Keccak320Domain, Keccak320Rate)
	}

	for i, in := range [][]byte{make([]byte, 80), seq} {
		digest := make([]byte, 40)
		if err := HashByteSlice320(digest, in); err != nil {
			t.Fatalf("HashByteSlice320: %v", err)
		}

		if got := hex.EncodeToString(digest); got != want[i] {
			t.Errorf("vector %d (domain %#02x, rate %d): got %s, want %s",
				i, Keccak320Domain, Keccak320Rate, got, want[i])
		}

		if got := hex.EncodeToString(refSponge(in, Keccak320Domain, Keccak320Rate, 40)); got != want[i] {
			t.Errorf("vector %d (domain %#02x, rate %d): reference sponge %s, want %s",
				i, Keccak320Domain, Keccak320Rate, got, want[i])
		}
	}
}

// With SHAKE's domain byte and the rate of SHAKE256, a keccak320 digest is
// SHAKE256 of the same 80 bytes with 40 bytes of output.
func TestHash320IsShake256(t *testing.T) {
	if Keccak320Domain != 0x1f || Keccak320Rate != 136 {
		t.Skipf("keccak320 domain %#02x, rate %d is not SHAKE256", Keccak320Domain, Keccak320Rate)
	}

	chunks := genChunks320(64, 321)
	digests := make([][40]byte, 64)

	if err := Hash320(digests, chunks); err != nil {
		t.Fatalf("Hash320: %v", err)
	}

	for i := range digests {
		h := sha3.NewShake256()
		h.Write(chunks[2*i][:])
		h.Write(chunks[2*i+1][:])

		want := make([]byte, 40)
		if _, err := h.Read(want); err != nil {
			t.Fatalf("SHAKE256: %v", err)
		}

		if !bytes.Equal(digests[i][:], want) {
			t.Fatalf("pair %d: keccak320 %x, SHAKE256 %x", i, digests[i], want)
		}
	}
}

// With the padding and the rate of keccak256, the first 32 bytes of a
// keccak320 digest are the keccak256 digest of the same 80 bytes.
func TestHash320PrefixIsKeccak256(t *testing.T) {
	if Keccak320Domain != 0x01 || Keccak320Rate != 136 {
		t.Skipf("keccak320 domain %#02x, rate %d is not the sponge of keccak256", Keccak320Domain, Keccak320Rate)
	}

	chunks := genChunks320(64, 320)
	digests := make([][40]byte, 64)

	if err := Hash320(digests, chunks); err != nil {
		t.Fatalf("Hash320: %v", err)
	}

	for i := range digests {
		h := sha3.NewLegacyKeccak256()
		h.Write(chunks[2*i][:])
		h.Write(chunks[2*i+1][:])

		if want := h.Sum(nil); !bytes.Equal(digests[i][:32], want) {
			t.Fatalf("pair %d: keccak320 prefix %x, keccak256 %x", i, digests[i][:32], want)
		}
	}
}

// genChunks320 deterministically generates 2*pairs 40-byte chunks from a seed.
func genChunks320(pairs int, seed int64) [][40]byte {
	r := rand.New(rand.NewSource(seed))
	chunks := make([][40]byte, 2*pairs)

	for i := range chunks {
		r.Read(chunks[i][:])
	}

	return chunks
}

// verifyHash320 checks Hash320 against the reference sponge, against the
// pure-Go fallback, for HashByteSlice320 parity and for in-place use.
func verifyHash320(t *testing.T, chunks [][40]byte) {
	t.Helper()

	pairs := len(chunks) / 2
	digests := make([][40]byte, pairs)

	if err := Hash320(digests, chunks); err != nil {
		t.Fatalf("Hash320 returned error: %v", err)
	}

	for i := 0; i < pairs; i++ {
		if want := referenceParent320(chunks[2*i], chunks[2*i+1]); digests[i] != want {
			t.Fatalf("pair %d/%d: digest mismatch vs the reference sponge\n got  %x\n want %x",
				i, pairs, digests[i], want)
		}
	}

	ref := make([][40]byte, pairs)
	keccak320_1_generic(ref, chunks)

	for i := 0; i < pairs; i++ {
		if digests[i] != ref[i] {
			t.Fatalf("pair %d/%d: optimized path != pure-Go generic\n opt %x\n gen %x",
				i, pairs, digests[i], ref[i])
		}
	}

	if pairs == 0 {
		return
	}

	flatChunks := make([]byte, 0, pairs*80)
	for _, c := range chunks {
		flatChunks = append(flatChunks, c[:]...)
	}

	flatDigests := make([]byte, pairs*40)
	if err := HashByteSlice320(flatDigests, flatChunks); err != nil {
		t.Fatalf("HashByteSlice320 error: %v", err)
	}

	for i := 0; i < pairs; i++ {
		if !bytes.Equal(flatDigests[40*i:40*i+40], digests[i][:]) {
			t.Fatalf("pair %d: HashByteSlice320 != Hash320\n bs  %x\n h   %x",
				i, flatDigests[40*i:40*i+40], digests[i][:])
		}
	}

	// In place: the digests overwrite the first half of the chunk buffer.
	inplace := append([][40]byte(nil), chunks...)
	if err := Hash320(inplace, inplace); err != nil {
		t.Fatalf("in-place Hash320 error: %v", err)
	}

	for i := 0; i < pairs; i++ {
		if inplace[i] != digests[i] {
			t.Fatalf("pair %d: in-place result differs\n got  %x\n want %x", i, inplace[i], digests[i])
		}
	}
}

func TestHash320Sizes(t *testing.T) {
	for _, n := range sizeSet {
		t.Run(fmt.Sprintf("pairs=%d", n), func(t *testing.T) {
			verifyHash320(t, genChunks320(n, int64(n)+1))
		})
	}
}

func TestHash320Large(t *testing.T) {
	verifyHash320(t, genChunks320(10000, 0x5eed))
}

func TestHash320Errors(t *testing.T) {
	for _, c := range []struct {
		name string
		err  error
		want error
	}{
		{"odd chunks", Hash320(make([][40]byte, 1), make([][40]byte, 3)), ErrOddChunks},
		{"short digests", Hash320(make([][40]byte, 1), make([][40]byte, 4)), ErrNotEnoughDigests},
		{"empty", Hash320(nil, nil), nil},
		{"chunks not mult 80", HashByteSlice320(make([]byte, 40), make([]byte, 79)), ErrChunksNotMultipleOf80},
		{"64-byte chunks", HashByteSlice320(make([]byte, 40), make([]byte, 64)), ErrChunksNotMultipleOf80},
		{"digests not mult 40", HashByteSlice320(make([]byte, 32), make([]byte, 80)), ErrDigestsNotMultipleOf40},
		{"byteslice short digests", HashByteSlice320(make([]byte, 40), make([]byte, 160)), ErrNotEnoughDigests},
	} {
		if !errors.Is(c.err, c.want) {
			t.Errorf("%s: got %v, want %v", c.name, c.err, c.want)
		}
	}
}

// TestForcedPaths320 runs keccak320 through the twin of every kernel the
// host CPU can execute (the forced cases select both hashes' kernels).
func TestForcedPaths320(t *testing.T) {
	for _, fc := range forcedCases {
		t.Run(fc.name, func(t *testing.T) {
			if !fc.supported {
				t.Skipf("host CPU does not support the %q path", fc.name)
			}

			restore := fc.apply()
			defer restore()

			for _, n := range []int{1, 2, 3, 5, 8, 17, 100, 1000} {
				verifyHash320(t, genChunks320(n, int64(n)*7+1))
			}
		})
	}
}

func BenchmarkHash320(b *testing.B) {
	for _, pairs := range []int{1, 8, 64, 1024, 200000} {
		b.Run(fmt.Sprintf("pairs=%d", pairs), func(b *testing.B) {
			chunks := genChunks320(pairs, 1)
			digests := make([][40]byte, pairs)

			b.SetBytes(int64(pairs * 80))
			b.ResetTimer()

			for i := 0; i < b.N; i++ {
				if err := Hash320(digests, chunks); err != nil {
					b.Fatal(err)
				}
			}

			b.ReportMetric(float64(b.Elapsed().Nanoseconds())/float64(b.N*pairs), "ns/pair")
		})
	}
}
