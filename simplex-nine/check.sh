#!/usr/bin/env bash
# Run in the source directory. When needed, fetch pinned dependencies first.
set -euo pipefail
cd "$(dirname "$0")"
if [ -x "$PWD/.local/elan/bin/lake" ]; then
  export ELAN_HOME="$PWD/.local/elan"
  export PATH="$ELAN_HOME/bin:$PATH"
fi
if [ ! -e .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]; then
  lake exe cache get
fi
python3 verify.py
d="$(mktemp -d "$PWD/.proofcheck.XXXXXXXX")"
trap 'rm -f "$d/SimplexNine.lean" "$d/SimplexNine.olean" "$d/SimplexNine.ilean" "$d/SimplexNine.olean.private" "$d/SimplexNine.olean.server" "$d/SimplexNine.ir" "$d/axioms.log"; rmdir "$d" || true' EXIT
proof=physics/proofs/monostable-homogeneous-simplex-dimension-nine.lean
cp "$proof" "$d/SimplexNine.lean"
echo "Compiling the self-contained proof"
lake env lean -j4 --root="$d" -o "$d/SimplexNine.olean" "$d/SimplexNine.lean" | tee "$d/axioms.log"
python3 - "$d/axioms.log" <<'PY'
import re,sys
report=open(sys.argv[1]).read()
found=re.search(r"'OMA\.Physics\.monostable_homogeneous_simplex_dimension_nine\.main' depends on axioms:\s*\[([^\]]*)\]", report)
if not found or set(re.split(r',\s*',found[1].strip())) != {'propext','Classical.choice','Quot.sound'}:
    raise SystemExit('Unexpected axiom report')
PY
echo "Replaying declarations with the kernel"
export LEAN_PATH="$d:$(lake env printenv LEAN_PATH)"
leanchecker -v SimplexNine
echo "PASS. Kernel replay and axiom audit completed."
