# syntax=docker/dockerfile:1
#
# The one build environment of lib/<platform>/libkeccaktree.a, for CI and
# for local builds alike (.github/scripts/build-libs.sh). Everything that
# decides the bytes of a library is pinned here:
#
# - the base image by digest,
# - every Debian package by the snapshot.debian.org timestamp below (plain
#   http: apt verifies the archive signatures either way).
#
# gcc and binutils build the Linux and Windows libraries, clang the macOS
# one (src/ needs no macOS SDK: the kernels are assembly and the C files
# only use compiler headers).
#
# So rebuilding this image, today or in a year, installs the same compilers,
# and the same src/ gives the same libraries. To move to newer toolchains,
# change the pins, rebuild lib/ and commit both together.
FROM debian:trixie-20261218-slim@sha256:faa19aad47c2bab02ff384beff2e98af8a452d6a089015a639b502e123d48979

ARG DEBIAN_SNAPSHOT=20261218T000000Z
RUN rm -f /etc/apt/sources.list.d/* \
 && printf '%s\n' \
    "deb [check-valid-until=no] http://snapshot.debian.org/archive/debian/${DEBIAN_SNAPSHOT} trixie main" \
    "deb [check-valid-until=no] http://snapshot.debian.org/archive/debian/${DEBIAN_SNAPSHOT} trixie-updates main" \
    "deb [check-valid-until=no] http://snapshot.debian.org/archive/debian-security/${DEBIAN_SNAPSHOT} trixie-security main" \
    > /etc/apt/sources.list \
 && apt-get -o Acquire::Retries=5 update -qq \
 && apt-get -o Acquire::Retries=5 install -y -qq --no-install-recommends \
      make \
      gcc-x86-64-linux-gnu binutils libc6-dev \
      gcc-aarch64-linux-gnu libc6-dev-arm64-cross \
      gcc-riscv64-linux-gnu libc6-dev-riscv64-cross \
      gcc-mingw-w64-x86-64-win32 \
      clang llvm qemu-user \
 && rm -rf /var/lib/apt/lists/*

# everything is built as any user under /build (see build-libs.sh)
RUN mkdir -m 1777 /build
ENV HOME=/build/home
