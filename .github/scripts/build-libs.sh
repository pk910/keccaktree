#!/usr/bin/env bash
#
# Builds lib/<platform>/libkeccaktree.a for every platform in the pinned
# build image (.github/docker/build.Dockerfile). CI runs exactly this, so a
# local build and the CI build of the same src/ are byte-identical, and CI
# rejects a pull request whose committed lib/ differs from its own build.
#
#   .github/scripts/build-libs.sh            rebuild lib/ (commit it with your change)
#   .github/scripts/build-libs.sh --check    build and compare with lib/, change nothing
#   .github/scripts/build-libs.sh --test     also run the C tests of the Linux libraries
#   .github/scripts/build-libs.sh --out DIR  write the libraries to DIR, leave lib/ alone
#                                            (with --check: compare DIR with lib/)
#
# Needs docker only. KT_BUILD_IMAGE names an image to use as it is.

set -euo pipefail
root="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$root"

platforms=(linux_amd64 linux_arm64 linux_riscv64 darwin_arm64 windows_amd64)
check=0 test=0 out=
while [ $# -gt 0 ]; do
	case "$1" in
	--check) check=1 ;;
	--test) test=1 ;;
	--out) out="$2"; shift ;;
	*) echo "usage: $0 [--check] [--test] [--out DIR]" >&2; exit 2 ;;
	esac
	shift
done

# The image is named after the hash of its Dockerfile. CI publishes each one
# to ghcr.io (build-image.yml); it is pulled from there, and built from the
# Dockerfile if it is not there (a new Dockerfile, or no network access to
# ghcr.io). Both give the same toolchain.
dockerfile=.github/docker/build.Dockerfile
image="${KT_BUILD_IMAGE:-}"
if [ -z "$image" ]; then
	image="${KT_BUILD_IMAGE_REPO:-ghcr.io/pk910/keccaktree-build}:$(sha256sum "$dockerfile" | cut -c1-12)"
	if ! docker image inspect "$image" >/dev/null 2>&1 &&
		! docker pull -q --platform linux/amd64 "$image" 2>/dev/null; then
		echo ">> building $image"
		DOCKER_BUILDKIT=1 docker build -q --platform linux/amd64 -t "$image" -f "$dockerfile" .github/docker
	fi
fi

stage="${out:-build/libs}"
rm -rf "$stage"
mkdir -p "$stage"
docker run --rm --network none --platform linux/amd64 --user "$(id -u):$(id -g)" \
	-v "$root/src:/in/src:ro" \
	-v "$root/.github/scripts/build-libs-container.sh:/in/build.sh:ro" \
	-v "$(cd "$stage" && pwd):/out" \
	-e KT_TEST="$test" "$image" bash /in/build.sh

if [ "$check" = 1 ]; then
	rc=0
	for p in "${platforms[@]}"; do
		for f in libkeccaktree.a libkeccaktree.a.sha256 libkeccaktree.a.buildinfo; do
			if ! cmp -s "$stage/$p/$f" "lib/$p/$f"; then
				echo "lib/$p/$f does not match a build of src/" >&2
				rc=1
			fi
		done
	done
	if [ $rc != 0 ]; then
		echo "run .github/scripts/build-libs.sh and commit lib/" >&2
	else
		echo "lib/ matches src/"
	fi
	exit $rc
fi
[ -n "$out" ] && exit 0

for p in "${platforms[@]}"; do
	mkdir -p "lib/$p"
	cp "$stage/$p"/libkeccaktree.a* "lib/$p/"
done
echo "lib/ rebuilt; commit it with your change"
