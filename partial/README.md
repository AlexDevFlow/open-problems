# Partial results on the physics questions

[Full index](../CATALOG.md) · [Answers and proof status](../README.md)

Each entry gives a bound or treats a restricted case. A successful replay confirms the specified computations. The general derivations and the cited inputs require separate review. The bounds below are those supported by these projects, without a claim that they are the best available.

## Restricted cases and certificates

| Question | What the argument covers | Limit |
| --- | --- | --- |
| [1 · Rank-seven stabilizer entropy](seven/) | Rational certificates for a four-vector overlap estimate. | Five coefficient tests use additional pair inequalities in the general case. |
| [15 · Random-cluster connectivity](connectivity/) | Nonnegative covariance through nine vertices for positive activities and $0<q<1$, with [extensions by composition](connectivity/chains.md). | The argument uses cited three-terminal results. It does not cover all graphs. |
| [16 · Three ququarts](ququarts/) | A central order-three obstruction for a specified transitive symmetry of 24 product rays. | General families need not have this symmetry. |
| [20 · Seven-qubit distance-two codes](code7/) | A separate certificate for [Xiang’s earlier upper bound of 25](https://doi.org/10.5281/zenodo.25004278). | The calculation does not decide whether dimension 25 is possible. |

Run these checks from the repository root. The connectivity replay uses a C++17 compiler, threads and Python 3.10 or later. See each project for its inputs and proof assumptions.

```sh
python3 partial/seven/check.py
./partial/connectivity/replay.sh
python3 partial/ququarts/check.py
python3 -I partial/code7/certificate.py
python3 -I partial/code7/replay.py
```

## Eight numerical bounds

| Question | Bound computed here | Method or input |
| --- | --- | --- |
| [27 · Cubic bond percolation](cubic/bond/) | Lower 0.2229 | Shortest paths and randomized tie breaking |
| [34 · Contact process](contact/) | Lower 1.566 | A generator inequality over $2^{20}$ states |
| [35 · Critical nuclear charge](charge/) | Upper 0.91102823 | A trial function and two integer evaluations |
| [37 · Oriented percolation](oriented/) | Lower 0.6387 | Finite-state drift calculation |
| [52 · Polycubes](animals/polycubes/) | Lower 6.92311307 | Counts through size 19 |
| [53 · Polyhexes](animals/polyhexes/) | Lower 4.93028961 | Counts through size 46 |
| [54 · Polyiamonds](animals/polyiamonds/) | Lower 2.86307360 and upper 3.58 | Counts through size 75 and a finite recursion |
| [61 · Cubic site percolation](cubic/site/) | Lower 0.26 | A shortest-path count. See the note for stronger reported bounds. |

Run `python3 partial/verify.py` from the repository root in an environment with Python 3.12 and NumPy 2.2.6. The [recorded run](bounds-check.txt) includes all eight intervals and five additional checks. Where an endpoint comes from the literature, the program compares against the recorded value. It does not derive that endpoint anew. The three animal projects cite their count tables and give data attribution. Direct enumeration checks the smaller sizes only.

## Two further bounds

* [59 · Honeycomb monomer-dimer entropy](../honeycomb/) rounds to **0.58170036637956956596** per vertex. Follow the project setup and run `./honeycomb/verify.sh` to check both implementations.
* [60 · Cubic ice on the diamond lattice](../diamond-ice/) has configuration constant between **1.50651803** and **1.52233639**. Follow the project setup and run `python3 -I diamond-ice/run.py`.

Both projects give intervals. They leave the exact values undetermined.
