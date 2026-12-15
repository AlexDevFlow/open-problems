#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
project=$PWD
# An explicit trusted cache must match both the toolchain and dependencies.
cache="${LEAN_PROJECT_CACHE:-}"
if [ -n "$cache" ] && [ -x "$cache/.local/elan/bin/lake" ] && cmp -s lean-toolchain "$cache/lean-toolchain" &&
   cmp -s <(sed 's/"name": "whiteNoise"/"name": "simplex9"/' lake-manifest.json) "$cache/lake-manifest.json" &&
   [ -f "$cache/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean" ]; then
  export ELAN_HOME="$cache/.local/elan"
  export PATH="$ELAN_HOME/bin:$PATH"
  cd "$cache"
elif [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]; then
  lake exe cache get
fi
temp="$(mktemp -d)"
trap 'rm -f "$temp"/WhiteNoise.* "$temp"/axioms.log; rmdir "$temp"' EXIT
cp "$project/WhiteNoise.lean" "$temp/"
lake env lean --version
lake env lean --root="$temp" -o "$temp/WhiteNoise.olean" "$temp/WhiteNoise.lean" | tee "$temp/axioms.log"
grep -Fxq "'WhiteNoise.main' depends on axioms: [propext, Classical.choice, Quot.sound]" "$temp/axioms.log"
export LEAN_PATH="$temp:$(lake env printenv LEAN_PATH)"
leanchecker -v WhiteNoise
echo "PASS. The counterexample compiled and replayed in the Lean kernel."
