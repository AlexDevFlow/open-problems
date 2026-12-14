# Honeycomb monomer-dimer entropy

For unit activities, the entropy per vertex rounds to **0.58170036637956956596**. The [research note](output/pdf/Honeycomb-entropy.pdf) and [proof and error analysis](certificate/README.md) give the two-sided bound. The exact value remains open.

## Result

The exact rational endpoints for the entropy per vertex, using natural logarithms, are

```text
0.5817003663795695659602684  ≤  h  ≤  0.5817003663795695659623662
```

The interval is about **1.49 trillion times narrower** than the one in [Abért, Csikvári and Hubai, Table 1](https://arxiv.org/pdf/1405.6740#page=15), the benchmark used by [Left to Solve](https://lefttosolve.com/physics/p/honeycomb-lattice-monomer-dimer-entropy). It agrees with the numerical estimate of [Li, Liu and Wang, Table 2](https://arxiv.org/pdf/2609.07899#page=7).

The calculation counts the same periodic graph in two directions. One direction gives upper and lower bounds on the infinite lattice. The other turns the bounds into two finite computations on strips of heights 22 and 24.

**Status** · AI-assisted research with OpenAI Codex. Both implementations were run locally. Independent review is welcome. This repository makes no claim of priority or acceptance by Left to Solve.

## Check both implementations

Run the following commands in this directory with Python 3.12 and a C++17 compiler that supports unsigned 128-bit integers. Allow at least 2 GB of free memory.

```sh
python3 -m venv .venv
source .venv/bin/activate
python3 -m pip install -r requirements.txt
./verify.sh
```

The script verifies the computed interval against the [claim](certificate/claim.json), rebuilds the C++ check, compares the recorded numbers and checks small graphs by direct enumeration. A successful run checks the computation. The transfer argument relating the finite matrices to the infinite lattice is in the proof.

## Reproduce the main interval

To run the Python certificate alone, use the same environment.

```sh
python3 -I certificate/run.py
```

The computation reads no data files. The final JSON line is recorded in output.txt. The proof of the inequality for every height and the arithmetic error analysis are in certificate/README.md. The listed interval in certificate/claim.json contains both the primary result and the independent check.

## Independent calculation

Run these commands from this directory using Clang or GCC with 128-bit integer support.

```sh
c++ -O3 -std=c++17 independent.cpp -o independent
./independent > independent.txt
python3 crosscheck.py
```

The C++ method stores one unsigned 128-bit value per state, applies the pair matrix directly in descending digit order and rotates in the opposite direction. Rotation by either one or minus one conjugates the even-column matching to the odd-column matching. The common-multiple trace proof applies to both directions. The integer scale, initial vector, iteration count and component quotient calculation differ from the main script.

Each row in independent.txt gives m and lower and upper numerators with denominator 2^96. The independent Python check uses 72-digit Decimal logarithms enlarged by 10^-60 to cover rounding. Each input integer is below 2^128 and all intermediates in the calculation of the logs have magnitude below 100. Correctly rounded Decimal logarithms and the few ensuing operations contribute far below 10^-60 in absolute error. The main certificate uses exact rational logarithm bounds instead.

The cross-check also constructs the full small transfer matrices directly from incoming and outgoing masks. It exercises every basis vector up to height 8, including maximal unsigned limb inputs. A separate vertex-deletion recursion for matchings checks four free rectangles and two periodic squares. The results are in audit.txt.

## Rebuild the note

With Tectonic, ReportLab and pdfrw installed, use the following commands.

```sh
mkdir -p tmp/pdfs output/pdf
tectonic -o tmp/pdfs honeycomb.tex
python3 layout.py
```
