#!/usr/bin/env bash
# Linux x86_64. Use a new, empty directory for the isolated toolchain.
set -euo pipefail
test "$(uname -sm)" = 'Linux x86_64'
work=$(realpath -m "${1:?supply a fresh installation directory}")
mkdir -p "$work"
test -z "$(ls -A "$work")" || { echo "Use an empty installation directory" >&2; exit 1; }
cd "$work"
mkdir bin lean
download() {
    curl --retry 3 -fsSL "$1" -o "$2"
    echo "$3  $2" | sha256sum -c -
}
download https://github.com/leanprover/lean4/releases/download/v4.34.1/lean-4.34.1-linux.tar.zst lean.tar.zst 47bf4bbd78f70c2e9670598ab7124d92b6efb7330ff33e5fbb4030f6fd72e4e4
tar --zstd -xf lean.tar.zst -C lean --strip-components=1
rm lean.tar.zst
download https://github.com/Zouuup/landrun/releases/download/v0.2.0/landrun-linux-amd64 bin/landrun 2738aa171a83246d98a24ef8afa756512b1f013b6ca7dcc95313276f8d41a8d6
chmod +x bin/landrun
export PATH="$work/lean/bin:$work/bin:$PATH"
lean --version
checkout_source() {
    mkdir "$1"
    curl --retry 3 -fsSL "https://codeload.github.com/leanprover/$1/tar.gz/$2" |
        tar -xz -C "$1" --strip-components=1
    # The archive contains the tracked files only. Verify the Git tree before building.
    ( cd "$1"; git init -q; git add -f .; test "$(git write-tree)" = "$3" )
}
checkout_source lean4export 076e8e57707e813375e8f9da8bf989799ace9680 453ea26e6e04de481ae90be77bf1677e6759465c
checkout_source comparator d03acab154d269c06e60e4de7e4cc85deebff94b 0e1065e165670ee2e0c589a83f94550479b4ede4
cd comparator
# Resolve the exact export dependency in the release manifest locally.
grep -q 076e8e57707e813375e8f9da8bf989799ace9680 lake-manifest.json
sed -i '/^\[\[require\]\]/,$d' lakefile.toml
printf '\n[[require]]\nname = "lean4export"\npath = "../lean4export"\n' >> lakefile.toml
lake update
lake build comparator lean4export:exe
ln -s ../comparator/.lake/build/bin/comparator ../bin/comparator
ln -s ../lean4export/.lake/build/bin/lean4export ../bin/lean4export
echo "Add $work/lean/bin and $work/bin to PATH."
