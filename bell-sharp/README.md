# Quantum sharpness of the Bell setting bound

The [question](https://lefttosolve.com/physics/p/sharp-quantum-bell-setting-bound) asks whether, for every X, A, B at least two, a quantum correlation can require all K = A^X - X(A - 1) settings on Bob's side to demonstrate nonlocality. The answer derived here is yes.

The [research note](output/pdf/Bell-setting-bound.pdf) gives two arguments. Sections 1–4 use the facets from [Zambrini Cruzeiro and Gisin, arXiv:2611.37893v1](https://arxiv.org/abs/2611.37893v1), with explicit quantum measurements and a convex mixture. Sections 5–9 give a specific mixing weight and a direct construction of the local model for every deletion. The state and measurements are independent of the deletion. The local weights depend on the deletion.

## Exact checks

Run these commands from this directory using Python 3. No third-party packages are needed for the checks.

```sh
python3 example.py
python3 check.py
python3 check.py 4 3 2
```

- The example independently builds the table for X = 3, A = B = 2. It evaluates all 256 deterministic strategies and expands every deletion model into its 128 weights.
- The general checker uses integer matrix products for the Bell pair, verifies the deterministic minimum and saturation for every Alice string, and checks every deletion. It also checks the full mixture directly for K at most 20. The default twelve runs cover 446 single-setting deletions. The three arguments request a specific X, A, B. The cost grows quickly with K.
- The generator in `witness.py` labels a free coordinate by -1. In the two-setting case the pair (0,0) represents the special setting. For any omitted setting, `local_model` yields each Alice string, its probability and the conditional probabilities that Bob answers 1 for the remaining settings. The product formula in Section 6 expands them into deterministic weights.
- `audit.txt` records the default test results. The general proof is mathematical. These finite checks are supplementary. The argument has not been formalized in Lean or independently reviewed.

## Typesetting

The note uses `bell.tex` for the text and mathematics. To rebuild with Tectonic, ReportLab and pdfrw installed, run the following commands.

```sh
mkdir -p tmp/pdfs output/pdf
tectonic -o tmp/pdfs bell.tex
python3 layout.py
```
