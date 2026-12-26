#!/usr/bin/env bash
#
# Runs INSIDE the build image (.github/docker/build.Dockerfile); start it
# through build-libs.sh. Builds libkeccaktree.a for every platform from
# /in/src into /out/<platform>/, always at the same path (/build/src) and
# without debug info, so the bytes depend on the sources and the image only.
#
# KT_TEST=1 also runs the C tests of the three Linux libraries (amd64 on the
# host CPU, arm64 and riscv64 under qemu-user). The macOS and Windows
# libraries are tested by CI on their own runners.

set -euo pipefail
mkdir -p /build/home
rm -rf /build/src /build/obj
cp -r /in/src /build/src
export SOURCE_DATE_EPOCH=0 LC_ALL=C TZ=UTC

cflags="-O3 -g0 -Wall -Werror -ffile-prefix-map=/build/src=."
# no macOS SDK in the image: -ffreestanding keeps the C files on the
# compiler's own headers
darwin_target=arm64-apple-macos11.0
printf '#!/bin/sh\nexec clang -target %s -ffreestanding "$@"\n' "$darwin_target" > /build/darwin-cc
chmod +x /build/darwin-cc

# The C objects (dispatcher and portable kernel) run on every CPU of their
# platform, before and without any feature check, so they are compiled for
# the platform's baseline, stated explicitly below, and audit() fails the
# build if they contain any instruction outside the lists here. Only the
# assembly kernels use extensions, and only after keccaktree_detect has
# seen the CPU report them. The three exceptions are guarded reads in
# keccaktree.c: xgetbv (after CPUID OSXSAVE), mrs MIDR_EL1 (after
# HWCAP_CPUID) and csrr vlenb (after hwprobe reports V).
x86_ok='mov|movabs|movz[bw][lq]|movs[bwl][lq]|lea|xor|or|and|not|neg|add|addq|sub|imul|inc|dec|cmp|test|sh[lr]|sar|ro[lr]|bt|set[a-z]+|cmov[a-z]+|j[a-z]+|call|ret|push|pop|nop[lw]?|xchg|cltq|cpuid|xgetbv|cs|data16|rex\.W'
arm_int='mov|movk|movz|movn|eor|eon|orr|orn|and|ands|bic|mvn|ror|lsl|lsr|asr|ubfx|add|adds|sub|subs|cmp|cmn|ccmp|tst|csel|cset|csinc|ldr|ldrb|ldur|ldp|str|strb|stur|stp|adrp|adr|b|b\.[a-z]+|bl|blr|br|ret|cbz|cbnz|tbz|tbnz|nop|bti|paciasp|autiasp'
arm_linux_ok="$arm_int|mrs|fmov|ushr|shl|zip1|zip2|ins|dup|umov"  # NEON is part of the ARMv8.0 baseline
riscv_ok='xor|xori|or|ori|and|andi|not|slli|srli|srai|sll|srl|add|addi|addw|addiw|sub|mv|li|lui|auipc|ld|sd|lbu|sb|lw|sw|ret|jalr|jr|j|jal|beq|bne|beqz|bnez|bltz|bgez|blt|bltu|bge|bgeu|csrr|nop|sext\.w|seqz|snez'

audit() { # platform objdump allowed-mnemonics
	local platform="$1" od="$2" ok="$3" dir="/build/obj/$1/audit" bad
	mkdir -p "$dir"
	(cd "$dir" && llvm-ar x "/out/$platform/libkeccaktree.a" keccak256_generic.o keccaktree.o)
	bad="$($od -d --no-show-raw-insn "$dir/keccak256_generic.o" "$dir/keccaktree.o" |
		sed -nE 's/^ *[0-9a-f]+:[ \t]+([a-z][a-zA-Z0-9.]*).*/\1/p' | sort -u | grep -vxE "$ok" || true)"
	if [ -n "$bad" ]; then
		echo "$platform: the C objects use instructions outside the baseline list:" $bad >&2
		exit 1
	fi
	if [ "$platform" = linux_riscv64 ] &&
		riscv64-linux-gnu-readelf -A "$dir/keccak256_generic.o" "$dir/keccaktree.o" | grep Tag_RISCV_arch | grep -qE '_(v|zb|zv)'; then
		echo "$platform: the C objects are built for more than rv64gc" >&2
		exit 1
	fi
}

build() { # platform cc ar extra-cflags
	local platform="$1" cc="$2" ar="$3" extra="$4" obj="/build/obj/$1" out="/out/$1"
	echo ">> $platform"
	mkdir -p "$out"
	make -s -C /build/src OUT_DIR="$obj" CC="$cc" AR="$ar" \
		CFLAGS="$cflags$extra" ASFLAGS=-g0 "$obj/lib/libkeccaktree.a"
	cp "$obj/lib/libkeccaktree.a" "$out/libkeccaktree.a"
	(
		cd "$out"
		{
			if [ "$cc" = /build/darwin-cc ]; then
				echo "$(clang --version | head -1) -target $darwin_target -ffreestanding, llvm-ar"
			else
				echo "$("$cc" --version | head -1), $("${cc%gcc}as" --version | head -1)"
			fi
			echo "CFLAGS: $cflags$extra"
		} > libkeccaktree.a.buildinfo
		sha256sum libkeccaktree.a > libkeccaktree.a.sha256
	)
}

run_test() { # platform cc runner...
	local platform="$1" cc="$2"
	shift 2
	"$cc" -O2 -static -I/build/src -o "/build/obj/$platform/test" /build/src/test.c "/out/$platform/libkeccaktree.a"
	echo ">> test $platform: $*"
	"$@" "/build/obj/$platform/test" | tail -1
}

build linux_amd64   x86_64-linux-gnu-gcc   x86_64-linux-gnu-ar   " -fno-plt -march=x86-64 -mtune=generic"
build linux_arm64   aarch64-linux-gnu-gcc  aarch64-linux-gnu-ar  " -fno-plt -march=armv8-a"
build linux_riscv64 riscv64-linux-gnu-gcc  riscv64-linux-gnu-ar  " -fno-plt -march=rv64gc -mabi=lp64d"
build windows_amd64 x86_64-w64-mingw32-gcc x86_64-w64-mingw32-ar " -march=x86-64 -mtune=generic"
# every arm64 Mac is an M1 or newer
build darwin_arm64  /build/darwin-cc "llvm-ar --format=darwin" " -mcpu=apple-m1"

audit linux_amd64   x86_64-linux-gnu-objdump   "$x86_ok"
audit windows_amd64 x86_64-w64-mingw32-objdump "$x86_ok"
audit linux_arm64   aarch64-linux-gnu-objdump  "$arm_linux_ok"
audit linux_riscv64 riscv64-linux-gnu-objdump  "$riscv_ok"
audit darwin_arm64  llvm-objdump               "$arm_int"

if [ "${KT_TEST:-}" = 1 ]; then
	run_test linux_amd64 x86_64-linux-gnu-gcc env
	run_test linux_arm64 aarch64-linux-gnu-gcc env KT_TEST_SHA3=1 qemu-aarch64 -cpu max
	q="qemu-riscv64 -cpu"
	run_test linux_riscv64 riscv64-linux-gnu-gcc $q rv64,zbb=false
	run_test linux_riscv64 riscv64-linux-gnu-gcc env KT_TEST_ZBB=1 KT_TEST_RVV=1 $q rv64,v=true,vlen=128
	run_test linux_riscv64 riscv64-linux-gnu-gcc env KT_TEST_ZBB=1 KT_TEST_RVV=1 KT_TEST_ZVKB=1 $q rv64,v=true,vlen=256,zvkb=true
	run_test linux_riscv64 riscv64-linux-gnu-gcc env KT_TEST_ZBB=1 KT_TEST_RVV=1 KT_TEST_ZVKB=1 $q rv64,v=true,vlen=1024,zvkb=true
fi
