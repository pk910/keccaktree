//go:build cgo && linux && arm64

package keccaktree

import "testing"

// selectKernel on cores the tests do not run on: one of every class a
// rule names, as HWCAP and the MIDR describe it.
func TestSelectKernelTable(t *testing.T) {
	for _, c := range []struct {
		name             string
		sha3, arm, apple bool
		part             int
		want             string
	}{
		{"Neoverse V3", true, true, false, 0xd84, "sha3_x3u"},
		{"Neoverse V3AE", true, true, false, 0xd83, "sha3_x3u"},
		{"Cortex-X4", true, true, false, 0xd82, "sha3_x3u"},
		{"Cortex-X925", true, true, false, 0xd85, "sha3_x3u"},
		{"Neoverse V2", true, true, false, 0xd4f, "sha3_x3s"},
		{"Cortex-X3", true, true, false, 0xd4e, "sha3_x3s"},
		{"Neoverse V1", true, true, false, 0xd40, "sha3_x3"},
		{"Neoverse N2", true, true, false, 0xd49, "sha3_x3"},
		{"Apple core under Linux", true, false, true, 0x22, "sha3_x3r"},
		{"other vendor with FEAT_SHA3", true, false, false, 0, "sha3_x2"},
		{"Neoverse N1", false, true, false, 0xd0c, "neon_x3"},
		{"Cortex-A76", false, true, false, 0xd0b, "neon_x3"},
		{"Cortex-A72", false, true, false, 0xd08, "neon_x2"},
		{"no MIDR", false, false, false, 0, "neon_x2"},
	} {
		if got := kernelNames[selectKernel(c.sha3, c.arm, c.apple, c.part)]; got != c.want {
			t.Errorf("%s: selected %s, want %s", c.name, got, c.want)
		}
	}
}
