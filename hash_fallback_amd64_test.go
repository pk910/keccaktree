//go:build amd64 && !(cgo && (linux || windows))

package keccaktree

// activePath mirrors fallback_amd64.go: the Go assembly copy of x86_x1
// where the CPU has BMI1 and BMI2, else the pure-Go code.
func activePath() string {
	if supportedCPU {
		return "x86_x1"
	}
	return "generic"
}

func forceFallback(supported bool) func() func() {
	return func() func() {
		s := supportedCPU
		supportedCPU = supported
		return func() { supportedCPU = s }
	}
}

var forcedCases = []forcedCase{
	{"generic", true, forceFallback(false)},
	{"x86_x1", hasBMI, forceFallback(true)},
}
