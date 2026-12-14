#!/usr/bin/env bash
# Run from any directory with Python 3.12, NumPy and a C++17 compiler.
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 -I certificate/run.py > "$work/primary.json"
python3 - "$work/primary.json" <<'PY'
import json, sys
from fractions import Fraction
from pathlib import Path
def endpoints(path):
    pair = json.loads(Path(path).read_text())["interval"]
    if len(pair) != 2 or not all(isinstance(v, str) for v in pair):
        raise SystemExit("Expected two decimal strings")
    return tuple(map(Fraction, pair))
a,b = endpoints("certificate/claim.json")
lo,hi = endpoints(sys.argv[1])
if not a <= lo <= hi <= b or (lo,hi) != endpoints("output.txt"):
    raise SystemExit("Primary interval differs from the recorded result")
print("PASS primary enclosure verified against claim and output")
PY
"${CXX:-c++}" -std=c++17 -O3 independent.cpp -o "$work/independent"
"$work/independent" > "$work/independent.txt"
diff -u independent.txt "$work/independent.txt"
python3 crosscheck.py
