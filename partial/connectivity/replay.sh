#!/bin/sh
set -eu
cd "$(dirname "$0")"
case "${1:-5}" in *[!0-9]*|0) echo 'Specify a positive thread count.' >&2; exit 1 ;; esac
python3 -c 'import sys; sys.exit(0 if sys.version_info >= (3,10) and __debug__ else "Use Python 3.10+ without optimization")'
work=$(mktemp -d "$PWD/.verify.XXXXXXXX")
trap 'rm -rf "$work"' EXIT
base=$PWD
cd "$work"
python3 -B "$base/census.py"
python3 -B "$base/verify.py" term9.txt
"${CXX:-c++}" -std=c++17 -O3 -pthread "$base/both.cpp" -o both
./both "${1:-5}" < term9.txt
"${CXX:-c++}" -std=c++17 -O3 "$base/shared.cpp" -o shared
for n in 3 4 5 6 7 8; do
    ./shared < "$base/graphs$n.txt"
done
python3 -B "$base/check.py"
python3 -B "$base/witness.py"
