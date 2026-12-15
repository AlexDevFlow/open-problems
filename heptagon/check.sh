#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
project=$PWD
cache="${LEAN_PROJECT_CACHE:-}"
temp="$(mktemp -d)"
trap 'rm -rf "$temp"' EXIT
python3 check.py
python3 combine.py "$temp/Heptagon.lean"
cmp Heptagon.lean "$temp/Heptagon.lean"
if [ -n "$cache" ] && [ -x "$cache/.local/elan/bin/lake" ] && cmp -s lean-toolchain "$cache/lean-toolchain" &&
   cmp -s <(sed 's/"heptagon"/"simplex9"/g' lake-manifest.json) "$cache/lake-manifest.json" &&
   [ -f "$cache/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean" ]; then
  export ELAN_HOME="$cache/.local/elan"
  export PATH="$ELAN_HOME/bin:$PATH"
  cd "$cache"
elif [ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]; then
  lake exe cache get
fi
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export ELAN_TOOLCHAIN="$(cat "$project/lean-toolchain")"
cd "$temp"
lean --version
lean -o Heptagon.olean Heptagon.lean | tee axioms.log
grep -Fxq "'Heptagon.seven_body' depends on axioms: [propext, Classical.choice, Quot.sound]" axioms.log
grep -Fxq "'Heptagon.seven_cartesian' depends on axioms: [propext, Classical.choice, Quot.sound]" axioms.log
export LEAN_PATH="$temp:$LEAN_PATH"
leanchecker -v Heptagon
echo "PASS. Heptagon.seven_body and Heptagon.seven_cartesian compiled and replayed from the combined source."
