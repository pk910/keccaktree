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
export ZIG_GLOBAL_CACHE_DIR=/build/home/zig ZIG_LOCAL_CACHE_DIR=/build/home/zig

cflags="-O3 -g0 -Wall -Werror -ffile-prefix-map=/build/src=."
zig_target=aarch64-macos.11.0
printf '#!/bin/sh\nexec zig cc -target %s "$@"\n' "$zig_target" > /build/zig-cc
chmod +x /build/zig-cc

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
			if [ "$cc" = /build/zig-cc ]; then
				echo "zig cc $(zig version) -target $zig_target, $(llvm-ar --version | grep -o 'LLVM version.*') llvm-ar"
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

build linux_amd64   x86_64-linux-gnu-gcc   x86_64-linux-gnu-ar   " -fno-plt"
build linux_arm64   aarch64-linux-gnu-gcc  aarch64-linux-gnu-ar  " -fno-plt"
build linux_riscv64 riscv64-linux-gnu-gcc  riscv64-linux-gnu-ar  " -fno-plt"
build windows_amd64 x86_64-w64-mingw32-gcc x86_64-w64-mingw32-ar ""
build darwin_arm64  /build/zig-cc          "llvm-ar --format=darwin" ""

if [ "${KT_TEST:-}" = 1 ]; then
	run_test linux_amd64 x86_64-linux-gnu-gcc env
	run_test linux_arm64 aarch64-linux-gnu-gcc env KT_TEST_SHA3=1 qemu-aarch64 -cpu max
	q="qemu-riscv64 -cpu"
	run_test linux_riscv64 riscv64-linux-gnu-gcc $q rv64,zbb=false
	run_test linux_riscv64 riscv64-linux-gnu-gcc env KT_TEST_ZBB=1 KT_TEST_RVV=1 $q rv64,v=true,vlen=128
	run_test linux_riscv64 riscv64-linux-gnu-gcc env KT_TEST_ZBB=1 KT_TEST_RVV=1 KT_TEST_ZVKB=1 $q rv64,v=true,vlen=256,zvkb=true
	run_test linux_riscv64 riscv64-linux-gnu-gcc env KT_TEST_ZBB=1 KT_TEST_RVV=1 KT_TEST_ZVKB=1 $q rv64,v=true,vlen=1024,zvkb=true
fi
