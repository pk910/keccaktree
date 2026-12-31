//go:build cgo && linux && arm64

package keccaktree

import _ "unsafe" // for go:linkname

// runtimeGetAuxv returns the auxiliary vector the kernel passed to the
// process, as the runtime read it at startup: pairs of tag and value.
//
//go:linkname runtimeGetAuxv runtime.getAuxv
func runtimeGetAuxv() []uintptr

// readMIDR reads MIDR_EL1 (cpu_linux_arm64.s). The register is not
// readable from user space: Linux emulates the read when it reports
// HWCAP_CPUID, and the instruction faults without it.
func readMIDR() uint64

// armFeatures is what AT_HWCAP and MIDR_EL1 report about the CPU the
// process runs on, read once at package initialization.
type armFeatures struct {
	sha3        bool // FEAT_SHA3 (EOR3/RAX1/XAR/BCAX)
	implementer int  // MIDR_EL1[31:24], 0 when the MIDR is not readable
	part        int  // MIDR_EL1[15:4]
}

var hostARM = detectARM()

func detectARM() armFeatures {
	const (
		atHWCAP    = 16
		hwcapCPUID = 1 << 11
		hwcapSHA3  = 1 << 17
	)

	var hwcap uintptr

	auxv := runtimeGetAuxv()
	for i := 0; i+1 < len(auxv); i += 2 {
		if auxv[i] == atHWCAP {
			hwcap = auxv[i+1]

			break
		}
	}

	f := armFeatures{sha3: hwcap&hwcapSHA3 != 0}

	if hwcap&hwcapCPUID != 0 {
		midr := readMIDR()
		f.implementer = int(midr>>24) & 0xff
		f.part = int(midr>>4) & 0xfff
	}

	return f
}
