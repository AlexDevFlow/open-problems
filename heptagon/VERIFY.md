# Verifying Chenciner’s seven-body problem

[Original question](https://lefttosolve.com/physics/p/centered-cocircular-central-configurations-seven-bodies) · [Written proof](heptagon.pdf) · [Full Lean source](Heptagon.lean) · [Local replay record](verification.txt)

## What was checked

The theorem **Heptagon.seven_cartesian** takes arbitrary positive masses and two real coordinates for each of seven bodies. It assumes unit norm, distinct coordinate pairs, the two zero first moments and the two Newtonian acceleration equations for a common real multiplier. The denominator is the cube of Euclidean distance. Each sum excludes the body itself. The conclusion quantifies over all pairs of masses and supplies a permutation and a rotation giving both coordinates of each vertex of the regular heptagon.

**Heptagon.seven_body** gives the angle version, accepting any labelling. It normalizes the masses internally and sorts the angles. The Cartesian theorem chooses the representatives in $[0,2\pi)$ inside its proof. Neither theorem assumes a mass symmetry, a minimum angular separation or the value of the multiplier.

The formal statement is local. No submission, independent human review, confirmation of priority or external approval is implied.

## Replay

Run **./check.sh** with Bash, Python 3 and Elan installed. The project pins Lean 4.33.1 and Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474. The first run needs access to fetch the pinned packages and cache. To reuse an existing trusted build, set LEAN_PROJECT_CACHE to the absolute path of a simplex-nine project with its local Elan installation. The script checks the toolchain and dependency manifests before reusing that build.

The script first runs the independent arithmetic checks for the written note. Then it combines the fifteen modules in dependency order, checks byte equality with Heptagon.lean and compiles that one source file in a fresh temporary directory. Its only import is Mathlib. The script checks the reported dependencies of each main theorem against propext, Classical.choice and Quot.sound, then runs leanchecker on the entire module. Success ends with PASS. For a minimal independent check one can copy Heptagon.lean alone into a project with the same Mathlib and run Lean on that file. No PDFs or Python outputs serve as proof inputs.

## Guide to the formal argument

- [Force](Force.lean), [SevenBody](SevenBody.lean) and [Cartesian](Cartesian.lean) handle the original equations, normalization, sorting and change of coordinates.
- [Moment](Moment.lean) proves the second moment bound from the equilibrium equations. [Rotation](Rotation.lean) applies it along arbitrary axes.
- [Curve](Curve.lean) and [Angular](Angular.lean) bound the cost of changing an angular gap. For a direct derivative proof, the quadratic coefficient in (5) is weakened from $55/72$ to $2/3$. The tangent to this polynomial at $5/24$ suffices. The resulting energy coefficient is $1039/6912$, which still exceeds $43/288$.
- [Centroid](Centroid.lean) bounds the finite change of the centroid. Its proof uses $\sin t+\sin^3(t)/6\le t$ for $t\ge0$ and applies it to the principal inverse sine of $|\sin t|$.
- [Energy](Energy.lean) sums the gap estimates. [Comparison](Comparison.lean) proves the non-strict comparison (2) and the separate rigidity implication when the uncorrected energy does not increase. This suffices because the cyclic relabelling preserves the uncorrected energy once mass equality is known.
- [Mass](Mass.lean) proves the weighted quadratic form bound. [Taylor](Taylor.lean) and [Regular](Regular.lean) give the strict upper bound $3293/5000$ on the regular trial energy by a seventh-degree lower bound for sine. The written proof uses an equivalent comparison via a cubic for the squared chord lengths.
- [Cyclic](Cyclic.lean) and [Ordered](Ordered.lean) close the comparison and deduce equal masses and equal gaps.

The [written proof](README.md) builds on [Zhiqiang Wang’s method](https://arxiv.org/abs/2211.14820). Run **./print.sh** with Pandoc and Tectonic to regenerate the PDF.
