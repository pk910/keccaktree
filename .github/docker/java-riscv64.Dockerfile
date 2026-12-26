# The riscv64 JDK and Maven the "Java - linux_riscv64 (qemu)" job tests with.
# Installing them takes minutes under emulation, so the job keeps the built
# image in the Actions cache, keyed by this file: change the line below to
# have it rebuilt with current packages.
#
# refreshed: 2026-12-16
FROM debian:trixie
RUN apt-get update -qq \
 && apt-get install -y -qq openjdk-21-jdk-headless maven \
 && rm -rf /var/lib/apt/lists/*
