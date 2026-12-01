#!/bin/sh
# Replay the local results against the exact upstream definitions and reduction.
set -eu

here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
root=$(CDPATH='' cd -- "$here/../.." && pwd)
upstream="$root/.local/open-math-agents"
revision=d6c777118f9f5f4a2c2a7c814df451d732472696
build=$(mktemp -d "$root/.local/a267297.XXXXXXXX")
trap 'rm -rf "$build"' EXIT
mkdir -p "$build/OMAStatements"

export ELAN_HOME="$root/.local/elan"
export PATH="$ELAN_HOME/bin:$PATH"
ELAN_TOOLCHAIN=$(cat "$root/lean-toolchain")
export ELAN_TOOLCHAIN

check() {
    lake -d "$root/.local/formal-conjectures" env sh -c '
        export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
        shift
        exec lean "$@"
    ' sh "$build" "$@"
}

stmt="$build/OMAStatements/S_oeis_a267297"
git -C "$upstream" show "$revision:statements/oeis-a267297.lean" > "$stmt.lean"
check -R "$build" -o "$stmt.olean" "$stmt.lean"
check -R "$here" -o "$build/PellCertificates.olean" "$here/PellCertificates.lean"

# R1's classification theorem is private to its source module.
combined="$build/A267297Verification.lean"
printf 'import PellCertificates\n' > "$combined"
git -C "$upstream" show "$revision:reductions/oeis-a267297.R1.lean" >> "$combined"
cat "$here/Upstream.lean" >> "$combined"
check -R "$build" "$combined"
