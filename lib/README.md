# Static libraries

`lib/<platform>/libkeccaktree.a` is the build of `src/` in one pinned build
environment, the Docker image of `.github/docker/build.Dockerfile`. Each
platform directory also has the library's `.sha256` and a `.buildinfo` with
the compiler, assembler and flags.

| Platform | Toolchain (in the build image) | Kernels |
|---|---|---|
| linux_amd64 | Debian gcc 14.2 / binutils 2.44 | avx512_x9d, avx512_x8d, avx512vl_x4d, avx512_x9, avx512_x8, avx512vl_x4, avx2_x10, avx2_x9, avx2_x6, avx2_x5, avx2_x8, avx2_x4, avx2_x2, x86_x1, generic |
| linux_arm64 | Debian gcc 14.2 cross / binutils 2.44 | sha3_x3, sha3_x3u, sha3_x3s, sha3_x3r, sha3_x2, neon_x3, scalar_x1, neon_x2, generic |
| linux_riscv64 | Debian gcc 14.2 cross / binutils 2.44 | rvv_zvkb, rvv, zbb_x1, rv64_x1, generic |
| darwin_arm64 | Debian clang 19.1 (`arm64-apple-macos11`), llvm-ar | sha3_x3, sha3_x3u, sha3_x3s, sha3_x3r, sha3_x2, neon_x3, scalar_x1, neon_x2, generic |
| windows_amd64 | Debian mingw-w64 gcc 14 / binutils 2.44 | avx512_x9d, avx512_x8d, avx512vl_x4d, avx512_x9, avx512_x8, avx512vl_x4, avx2_x10, avx2_x9, avx2_x6, avx2_x5, avx2_x8, avx2_x4, avx2_x2, x86_x1, generic |


## One build, locally and in CI

    .github/scripts/build-libs.sh            # rebuild lib/ (needs docker only)
    .github/scripts/build-libs.sh --check    # build and compare with lib/
    .github/scripts/build-libs.sh --test     # also run the Linux C tests (arm64, riscv64 under qemu)

The image pins everything that decides the bytes of a library: the base
image by digest and every Debian package by a snapshot.debian.org timestamp
(the snapshot archive keeps every package version; the regular mirrors do
not). The build runs without network at a fixed path and emits no debug
info or timestamps. The same `src/` therefore gives the same five libraries
on any machine, byte for byte. CI publishes the image to
`ghcr.io/pk910/keccaktree-build`, tagged with the hash of its Dockerfile;
`build-libs.sh` pulls it and builds the Dockerfile itself when it is not
there.

All five are cross-compiled with stock Debian compilers: gcc for Linux and
Windows (mingw-w64), clang for macOS. `src/` needs no macOS SDK.

## Baseline instructions only in the C code

The dispatcher and the portable kernel are C and run before, or without,
any CPU feature check. They are compiled for each platform's baseline
(`-march=x86-64`, `-march=armv8-a`, `-march=rv64gc`, `-mcpu=apple-m1`), and
the build disassembles them and fails on any instruction outside a baseline
list. Only the assembly kernels use extensions, after `keccaktree_detect`
has seen the CPU report them.

CI runs the same script on every pull request and on main and fails unless
its build is identical to the committed `lib/`. So:

- A pull request that changes `src/` runs `build-libs.sh` and commits the
  rebuilt `lib/` with it. These are the final libraries, not placeholders:
  CI commits nothing.
- The committed libraries are always exactly what CI builds from the
  committed sources. Anything proved or measured about `lib/` (the Lean
  proofs import their programs from these archives) is about what users link.
- CI then links each library with its platform's own compiler (gcc on Linux,
  Apple clang, MSYS2 gcc) and runs the C tests and the bindings on real
  hardware.

To change a toolchain, change the pins in the Dockerfile, rebuild `lib/` and
commit both together.

On main, the *Attest Static Libraries* workflow
(`.github/workflows/build-static-libs.yml`) records a GitHub build
provenance attestation for the committed libraries after that check:

    gh attestation verify lib/linux_amd64/libkeccaktree.a -R pk910/keccaktree
