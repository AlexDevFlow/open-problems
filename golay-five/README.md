# Bounded search for the five-layer Golay circuit

The inputs are the three OpenQASM circuits from [Tolga Mert Gülebay, Zenodo 24938991](https://doi.org/10.5281/zenodo.24938991). The target is the [Left to Solve circuit question](https://lefttosolve.com/physics/p/golay-logical-zero-five-cnot-layers).

No solution was found. The search kept the initial Hadamards fixed. For the 45-gate circuit it removed one to six gates, trying to complete the retained layers with a total of at most 44 gates. For both depth-six seeds it discarded layer six and tested up to three further removals. Each inserted CNOT changes the residual binary parity matrix by a rank-at-most-one matrix. Branches with insufficient remaining gates are discarded. The logs are exploration records, with no global lower-bound claim.

## Reproduce the search

Download the supplement ZIP from the Zenodo record linked above. Use Python 3.10 or later and a C++17 compiler. From this directory, replace the archive path below with the path to your copy.

```sh
python3 prepare.py /path/to/supplement.zip
c++ -O3 -std=c++17 edit.cpp -o edit
./edit 1 < inputs/golay_45cx_depth5.qasm.in
```

The preparation script checks the archive hash and verifies the cyclic Golay parity conditions on the full circuits. Each generated file starts with eleven Hadamard indices, then lists zero-based layer, control and target triples. Only the first five CNOT layers enter the search.

To reproduce all three logs, run the following in Bash. Each invocation tests a single removal count. The six-removal run is the slowest. A successful comparison produces no diff.

```bash
set -eo pipefail
for d in 1 2 3 4 5 6; do
  ./edit "$d" < inputs/golay_45cx_depth5.qasm.in
done | diff -u results/depth5.txt -
for seed in a b; do
  for d in 0 1 2 3; do
    ./edit "$d" < "inputs/golay_43cx_depth6_${seed}.qasm.in"
  done | diff -u "results/depth6_$seed.txt" -
done
```

In each row, `subsets` counts removal choices, `searched` counts choices passing the initial rank test and `nodes` counts recursive calls. The twelve final counts group removal choices by residual rank from 0 to 11.
