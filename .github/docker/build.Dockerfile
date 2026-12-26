# syntax=docker/dockerfile:1
#
# The one build environment of lib/<platform>/libkeccaktree.a, for CI and
# for local builds alike (.github/scripts/build-libs.sh). Everything that
# decides the bytes of a library is pinned here:
#
# - the base image by digest,
# - every Debian package by the snapshot.debian.org timestamp below (plain
#   http: the base image has no CA certificates yet, and apt verifies the
#   archive signatures either way),
# - zig (the macOS toolchain: clang plus the macOS headers, which Debian
#   cannot ship) by the sha256 of its release tarball.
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
      ca-certificates make xz-utils \
      gcc-x86-64-linux-gnu binutils libc6-dev \
      gcc-aarch64-linux-gnu libc6-dev-arm64-cross \
      gcc-riscv64-linux-gnu libc6-dev-riscv64-cross \
      gcc-mingw-w64-x86-64-win32 \
      llvm qemu-user \
 && rm -rf /var/lib/apt/lists/*

ARG ZIG_VERSION=0.17.1
ADD --checksum=sha256:3581863e3cbcfd0fce0efc682ce7e9e93da96668a977791d356a26d2a7e9b17a \
    https://ziglang.org/download/${ZIG_VERSION}/zig-x86_64-linux-${ZIG_VERSION}.tar.xz /opt/zig.tar.xz
RUN mkdir /opt/zig && tar -xJf /opt/zig.tar.xz -C /opt/zig --strip-components=1 && rm /opt/zig.tar.xz \
 && ln -s /opt/zig/zig /usr/local/bin/zig

# everything is built as any user under /build (see build-libs.sh)
RUN mkdir -m 1777 /build
ENV HOME=/build/home
