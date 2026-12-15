# Open problems in mathematics and physics

[Browse the 68 physics questions](CATALOG.md) from the original Left to Solve list. Five projects give answers to the stated questions, fourteen give [partial results](partial/), and one records a bounded search. The remaining questions are indexed for reference.

## Answers with Lean proofs

| Question | Answer | Scope of verification |
| --- | --- | --- |
| [7 · Three-qubit white noise](white-noise/) | No. A rank-four PPT state stays entangled at the proposed noise level. | [Lean counterexample](white-noise/WhiteNoise.lean) and [kernel replay](white-noise/audit.txt). The written argument reaches the exact threshold for this state. The global maximum is undetermined here. |
| [14 · Monostable simplex in dimension nine](simplex-nine/) | A homogeneous 9-simplex has at least two stable facets. | [Lean proof](simplex-nine/physics/proofs/monostable-homogeneous-simplex-dimension-nine.lean) and [integer certificate checker](simplex-nine/verify.py). |
| [17 · Chenciner’s seven-body problem](heptagon/) | Only a regular heptagon with equal masses satisfies the stated centered co-circular Newtonian equations. | [Proof note](heptagon/heptagon.pdf), [Lean source](heptagon/Heptagon.lean) and [replay guide](heptagon/VERIFY.md) for the angle and Cartesian statements. |

## Proposed answers with computational checks

These proofs also use mathematical arguments that need independent review.

| Question | Proposed answer | What the programs check |
| --- | --- | --- |
| [4 · Quantum Bell setting bound](bell-sharp/) | Bob can need all $A^X-X(A-1)$ settings. | [446 deletion checks](bell-sharp/audit.txt) for finite examples. The [note](bell-sharp/output/pdf/Bell-setting-bound.pdf) gives the general construction. |
| [28 · Burrau’s three-body problem](burrau-python/) | The lightest body escapes, the heavier pair stays bounded and the motion remains collision-free. | [Python](burrau-python/run.py) and [C++](burrau/validate.cpp) enclose the trajectory through a finite time. They share the analytic estimates for later times. |

## Partial results and searches

The [partial results index](partial/) separates bounds, conditional arguments and results for restricted families. It includes a [nine-vertex connectivity calculation](partial/connectivity/), a [certificate of an earlier seven-qubit bound](partial/code7/) and [eight numerical bounds with a shared replay](partial/verify.py).

The [five-layer Golay search](golay-five/) found no circuit with at most 44 CNOTs in the tested neighborhoods of three published circuits. The [logs](golay-five/results/) cover that search only.

## Reproduce the answers

From the repository root, with Bash, Python 3 and Elan installed, run the following commands. The first Lean run needs access to the pinned dependencies.

```sh
./white-noise/check.sh
python3 simplex-nine/verify.py
./simplex-nine/check.sh
./heptagon/check.sh
(cd bell-sharp && python3 check.py)
```

For Burrau, the Python replay used Python 3.12 and NumPy 2.5.5. The second implementation requires a C++17 compiler and GMP. The shorter checks test the terminal enclosures and arithmetic. Run both integrations to repeat the trajectory calculations.

```sh
python3 burrau-python/checks.py
python3 burrau/test_terminal.py
python3 -I burrau-python/run.py
python3 burrau/run.py
```

## About this collection

This work was developed with OpenAI Codex. Project notes cite their inputs and prior work. Verification refers to local checks. This collection makes no claim of priority, peer review or acceptance by Left to Solve.
