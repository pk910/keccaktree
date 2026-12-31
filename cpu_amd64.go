//go:build amd64

package keccaktree

// cpuidex runs CPUID with EAX = leaf and ECX = sub (cpu_amd64.s).
func cpuidex(leaf, sub uint32) (eax, ebx, ecx, edx uint32)

// xgetbv0 reads XCR0, the register state the OS saves and restores
// (cpu_amd64.s). XGETBV faults unless CPUID.1:ECX[27] (OSXSAVE) is set.
func xgetbv0() uint64

// x86Features is what CPUID and XCR0 report about the CPU the process
// runs on, read once at package initialization.
type x86Features struct {
	maxLeaf       uint32
	bmi           bool // BMI1 and BMI2
	avx2, avx512  bool // usable: CPUID and the OS register state
	intel, amd    bool // GenuineIntel; AuthenticAMD or HygonGenuine
	family, model int
}

var hostX86 = detectX86()

func detectX86() x86Features {
	var f x86Features

	maxLeaf, ebx, ecx, edx := cpuidex(0, 0)
	f.maxLeaf = maxLeaf
	// the vendor string in EBX, EDX, ECX
	f.intel = ebx == 0x756e6547 && edx == 0x49656e69 && ecx == 0x6c65746e
	f.amd = (ebx == 0x68747541 && edx == 0x69746e65 && ecx == 0x444d4163) ||
		(ebx == 0x6f677948 && edx == 0x6e65476e && ecx == 0x656e6975)

	if maxLeaf < 7 {
		return f
	}

	eax, _, ecx, _ := cpuidex(1, 0)

	f.family = int(eax>>8) & 0xf
	f.model = int(eax>>4) & 0xf
	if f.family == 0xf {
		f.family += int(eax>>20) & 0xff
	}

	if f.family >= 6 {
		f.model |= (int(eax>>16) & 0xf) << 4
	}

	// XCR0: bits 1 and 2 for the XMM and YMM state, 5 to 7 for the
	// opmask registers and the ZMM state.
	var osYMM, osZMM bool

	const (
		xsave   = 1 << 26
		osxsave = 1 << 27
		avx     = 1 << 28
	)

	if ecx&(xsave|osxsave) == xsave|osxsave {
		xcr0 := xgetbv0()
		osYMM = xcr0&0x6 == 0x6
		osZMM = xcr0&0xe6 == 0xe6
	}

	hasAVX := osYMM && ecx&avx != 0

	_, ebx, _, _ = cpuidex(7, 0)

	const (
		bmi1     = 1 << 3
		avx2     = 1 << 5
		bmi2     = 1 << 8
		avx512f  = 1 << 16
		avx512bw = 1 << 30
		avx512vl = 1 << 31
	)

	f.bmi = ebx&(bmi1|bmi2) == bmi1|bmi2
	f.avx2 = hasAVX && ebx&avx2 != 0
	f.avx512 = osZMM && ebx&(avx512f|avx512bw|avx512vl) == avx512f|avx512bw|avx512vl

	return f
}
