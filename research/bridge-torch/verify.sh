#!/usr/bin/env bash
# Run this from the project directory after fetching Mathlib's cache.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
out=$(mktemp -d "$PWD/.bridge-check.XXXXXXXX")
trap 'rm -rf -- "$out"' EXIT
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
lean --version
for module in BridgeRecurrence SmallBridge; do
    file="$module.lean"
    echo "Checking $file"
    if command -v sha256sum >/dev/null; then sha256sum "$file"; else shasum -a 256 "$file"; fi
    if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)([^[:alnum:]_]|$)' "$file"; then
        echo "Unexpected trust-sensitive keyword" >&2
        exit 1
    fi
    lean -j1 -DElab.async=false -DautoImplicit=false -DrelaxedAutoImplicit=false \
        -DwarningAsError=true -o "$out/$module.olean" "$file" | tee "$out/elaboration"
    expected=$(grep -c '^#print axioms ' "$file")
    count=$(grep -cF 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$out/elaboration")
    test "$expected" -gt 0 && test "$count" -eq "$expected" || exit 1
    leanchecker --verbose "$module" | tee "$out/replay"
    grep -Fxq "replaying $module" "$out/replay"
    echo "$module passed kernel replay ($count axiom checks)."
done
