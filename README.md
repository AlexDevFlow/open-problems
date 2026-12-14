# Open problems in mathematics and physics

[Browse all 68 problems](CATALOG.md) from the original Left to Solve physics list. Five have work here, ranging from a Lean proof to a search that came up empty.

| Problem | What we found | Evidence |
| --- | --- | --- |
| [Monostable simplex in dimension nine](simplex-nine/) | A homogeneous 9-simplex has at least two stable facets. | [Lean proof](simplex-nine/physics/proofs/monostable-homogeneous-simplex-dimension-nine.lean) and [integer certificate checker](simplex-nine/verify.py) |
| [Quantum Bell setting bound](bell-sharp/) | A proposed proof that Bob can need all $A^X-X(A-1)$ settings. | [Four-page note](bell-sharp/output/pdf/Bell-setting-bound.pdf) and [446 exact deletion checks](bell-sharp/audit.txt) |
| [Honeycomb monomer-dimer entropy](honeycomb/) | The entropy per vertex rounds to **0.58170036637956956596**. The exact value remains open. | [Research note](honeycomb/output/pdf/Honeycomb-entropy.pdf) and [two-sided bound](honeycomb/certificate/) |
| [Cubic ice on the diamond lattice](diamond-ice/) | The configuration constant lies between **1.50651803** and **1.52233639**. The exact value remains open. | [Proof](diamond-ice/README.md), [integer checks](diamond-ice/run.py) and [cross-checks](diamond-ice/crosscheck.py) |
| [Five-layer Golay circuit](golay-five/) | No circuit with at most 44 CNOTs turned up in a bounded search around three published circuits. The question remains open. | [Search code](golay-five/edit.cpp) and [run logs](golay-five/results/) |

## Reproduce the results

From the repository root, run these two checks with Python 3 and its standard library.

```sh
python3 simplex-nine/verify.py
(cd bell-sharp && python3 check.py)
```

- **Simplex** — Run `./simplex-nine/check.sh` with Elan installed to compile the proof, check its axioms and replay the declarations in the Lean kernel. The first run downloads the pinned dependencies.
- **Bell** — The examples test the construction in twelve finite cases. The general argument is in the note and awaits independent review.
- **Honeycomb** — Follow the [setup instructions](honeycomb/README.md) for Python 3.12, NumPy and C++17. Run `./honeycomb/verify.sh` to check both implementations.
- **Cubic ice** — Follow the [setup instructions](diamond-ice/README.md) for Python 3.12 and NumPy. Run `python3 -I diamond-ice/run.py` to reproduce both endpoints.
- **Golay** — Follow the [search instructions](golay-five/README.md) to prepare the original circuits from the authors’ archive and repeat the searches.

## About this collection

This work was developed with OpenAI Codex. The project directories cite the prior results and data they use. Verification here refers to local checks. This collection makes no claim of priority, peer review or acceptance by Left to Solve.
