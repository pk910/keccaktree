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
| darwin_arm64 | zig cc 0.17.1 (clang, macOS 11 target), llvm-ar | sha3_x3, sha3_x3u, sha3_x3s, sha3_x3r, sha3_x2, neon_x3, scalar_x1, neon_x2, generic |
| windows_amd64 | Debian mingw-w64 gcc 14 / binutils 2.44 | avx512_x9d, avx512_x8d, avx512vl_x4d, avx512_x9, avx512_x8, avx512vl_x4, avx2_x10, avx2_x9, avx2_x6, avx2_x5, avx2_x8, avx2_x4, avx2_x2, x86_x1, generic |


## One build, locally and in CI

    .github/scripts/build-libs.sh            # rebuild lib/ (needs docker only)
    .github/scripts/build-libs.sh --check    # build and compare with lib/
    .github/scripts/build-libs.sh --test     # also run the Linux C tests (arm64, riscv64 under qemu)

The image pins everything that decides the bytes of a library: the base
image by digest, every Debian package by a snapshot.debian.org timestamp,
and zig (the macOS toolchain) by the hash of its release tarball. The build
runs without network at a fixed path and emits no debug info or timestamps.
The same `src/` therefore gives the same five libraries on any machine,
byte for byte.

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
