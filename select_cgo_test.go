//go:build cgo && ((linux && amd64) || (windows && amd64) || (linux && arm64) || (darwin && arm64) || (linux && riscv64))

package keccaktree

import (
	"testing"

	ktcgo "github.com/pk910/keccaktree/cgo"
)

// The Go bindings and the C library select the kernel by the same rules,
// written twice (bindings_*.go / select_amd64.go and keccaktree_detect in
// src/keccaktree.c): on the CPU the test runs on they must agree.
func TestSelectionMatchesC(t *testing.T) {
	if got, want := activePath(), ktcgo.Detect(); got != want {
		t.Fatalf("Go selects %q, keccaktree_detect %q", got, want)
	}
}

// The pure-Go keccak320 and the linked C library are each built for one
// domain byte and one rate: they must be the same ones.
func TestKeccak320ParametersMatchC(t *testing.T) {
	if got := ktcgo.Keccak320Rate(); got != Keccak320Rate {
		t.Fatalf("the C library was built with keccak320 rate %d, the Go code with %d", got, Keccak320Rate)
	}

	if got := ktcgo.Keccak320Domain(); got != Keccak320Domain {
		t.Fatalf("the C library was built with keccak320 domain byte %#02x, the Go code with %#02x",
			got, Keccak320Domain)
	}
}
