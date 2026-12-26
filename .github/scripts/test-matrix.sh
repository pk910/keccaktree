#!/usr/bin/env bash
#
# Cross-architecture / cross-CPU-feature test matrix for the Go bindings.
#
# Cross-compiles a statically linked cgo test binary per Linux target (linking
# lib/<platform>/libkeccaktree.a) and runs it under qemu-user with several -cpu
# models, so every runtime-detected path (and the pure-Go fallback) runs on one
# host. KECCAKTREE_EXPECT_PATH makes the binary assert which path(s) it may select.
#
# NOTE: qemu-user (TCG) cannot emulate AVX-512; that tier (avx512_x9d,
# avx512_x8d, avx512vl_x4d, avx512_x9, avx512_x8, avx512vl_x4) only runs
# natively, in TestForcedPaths.
# RISC-V selection reads riscv_hwprobe, which qemu-user answers from -cpu.

set -u
cd "$(cd "$(dirname "$0")/../.." && pwd)"

LDFLAGS='-linkmode external -extldflags "-static"'
BIN_DIR="$(mktemp -d)"
fail=0

build() { # arch cc
	local arch="$1" cc="$2"
	echo ">> building $arch test binary"
	if ! CGO_ENABLED=1 GOOS=linux GOARCH="$arch" CC="$cc" \
		go test -c -ldflags "$LDFLAGS" -o "$BIN_DIR/$arch.test" .; then
		echo "BUILD FAIL $arch"
		fail=1
	fi
}

# amd64 without cgo: the pure-Go code, or the Go assembly copy of x86_x1
build_nocgo() {
	echo ">> building amd64 test binary without cgo"
	if ! CGO_ENABLED=0 GOOS=linux GOARCH=amd64 go test -c -o "$BIN_DIR/amd64-nocgo.test" .; then
		echo "BUILD FAIL amd64-nocgo"
		fail=1
	fi
}

run() { # arch qemu cpu expect
	local arch="$1" qemu="$2" cpu="$3" expect="$4"
	local log="$BIN_DIR/$arch.log"
	KECCAKTREE_EXPECT_PATH="$expect" "$qemu" -cpu "$cpu" "$BIN_DIR/$arch.test" \
		-test.run 'TestHash|TestZeroHashChain|TestErrors|TestForcedPaths|TestActivePathMatchesEnv|TestSelect' \
		>"$log" 2>&1
	local rc=$?
	if [ $rc -eq 0 ]; then
		printf '  PASS  %-11s %-32s -> %s\n' "$arch" "$cpu" "$expect"
	else
		printf '  FAIL  %-11s %-32s -> %s\n' "$arch" "$cpu" "$expect"
		grep -E '^(---|    |FAIL|panic|SIGILL|SIGSEGV)' "$log" | head -10 | sed 's/^/        /'
		fail=1
	fi
}

go version
# keccak256_x1_amd64.s is generated from src/keccak256_x86_x1.S
if ! python3 .github/scripts/gen_x86_x1_goasm.py --check; then
	echo "GENERATED FILE OUT OF DATE"
	fail=1
fi

build amd64 gcc
build_nocgo
build arm64 aarch64-linux-gnu-gcc
build riscv64 riscv64-linux-gnu-gcc

# Selection reads the CPU's feature bits and identification only (vendor,
# family, MIDR), so every -cpu model has exactly one kernel, and
# TestSelectionMatchesC checks that Go and the C library agree on it.
# The AVX2 kernels need BMI1/BMI2 for their x86_x1 tail; BMI without AVX2
# runs x86_x1 alone. qemu's "max" arm64 CPU has no known implementer.

echo "=== matrix ==="
run amd64 qemu-x86_64  'qemu64'     generic
run amd64 qemu-x86_64  'Haswell'    avx2_x8
run amd64 qemu-x86_64  'EPYC'       avx2_x5
run amd64 qemu-x86_64  'EPYC-Milan' avx2_x9
run amd64 qemu-x86_64  'Haswell,avx2=off' x86_x1
run amd64 qemu-x86_64  'Haswell,bmi1=off,bmi2=off' generic
run amd64-nocgo qemu-x86_64 'qemu64'  generic
run amd64-nocgo qemu-x86_64 'Haswell' x86_x1
run amd64-nocgo qemu-x86_64 'Haswell,bmi2=off' generic
run arm64 qemu-aarch64 'cortex-a57' neon_x2
run arm64 qemu-aarch64 'max'        sha3_x2
run arm64 qemu-aarch64 'neoverse-n1' neon_x3
run arm64 qemu-aarch64 'neoverse-n2' sha3_x3
run riscv64 qemu-riscv64 'rv64,zbb=false'                 rv64_x1
run riscv64 qemu-riscv64 'rv64'                           zbb_x1
run riscv64 qemu-riscv64 'rv64,v=true,vlen=128'           zbb_x1
run riscv64 qemu-riscv64 'rv64,v=true,vlen=256'           rvv
run riscv64 qemu-riscv64 'rv64,v=true,vlen=128,zbb=false' rvv
run riscv64 qemu-riscv64 'rv64,v=true,vlen=128,zvkb=true' rvv_zvkb

echo "=== result: $([ $fail -eq 0 ] && echo ALL GREEN || echo FAILURES) ==="
exit $fail
