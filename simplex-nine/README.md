# A homogeneous 9-simplex has at least two stable facets

The answer to the [Left to Solve question](https://lefttosolve.com/physics/p/monostable-homogeneous-simplex-dimension-nine) is **no**. The argument below applies the obstruction in [Papp, Regős, Domokos and Bozóki, Corollary 6 and Theorem 7](https://arxiv.org/pdf/2302.04252#page=5) to the polar simplex. The projection criterion is closely related to [Bozóki et al., §6.1](https://arxiv.org/pdf/2103.12769#page=15). This is a deduction from prior work. No priority claim is intended.

## What the proof establishes

The [complete Lean file](physics/proofs/monostable-homogeneous-simplex-dimension-nine.lean) proves that for any ten affinely independent points in real nine-dimensional space, there are two distinct stable facets. The theorem `atLeastTwo` states this directly. The theorem `main` rules out the existence of a simplex with exactly one stable facet.

The proof uses the arithmetic mean of the ten vertices as the uniform centroid. The point on a facet is expressed as a convex combination with every coefficient strictly positive except the one for the omitted vertex, which is zero. Orthogonality to each vector from that point to a facet vertex makes it the projection onto the affine hull. This formulation excludes projections on the boundary.

## From the simplex to ten vectors

Translate the centroid to zero and write the vertices as $v_0,\ldots,v_9$. Each barycentric coordinate is affine, with value $1/10$ at zero. Thus there are vectors $r_i$ such that

$$
\lambda_i(x)=\frac{1-r_i\cdot x}{10},\qquad \sum_{i=0}^9 r_i=0.
$$

The sum follows from $\sum_i\lambda_i(x)=1$. Also $r_i\cdot v_j=1-10\delta_{ij}$. In particular the $r_i$ are nonzero and affinely independent. Indeed, dotting an affine dependence with each $v_j$ makes its $j$th coefficient vanish. Their convex hull is a simplex whose ten vertices, with equal masses, have centroid zero.

The facet opposite $v_i$ lies in $r_i\cdot x=1$. The orthogonal projection of zero to that plane is $r_i/\|r_i\|^2$. The projection lies in the relative interior exactly when all the other barycentric coordinates are positive. Equivalently,

$$
F_i\text{ is stable}\quad\Longleftrightarrow\quad
r_i\cdot r_j < \|r_i\|^2\quad\text{for every }j\ne i.
$$

This is exactly the condition for $r_i$ to be an unstable vertex of the equal-mass polar simplex. A vector of largest norm satisfies it by strictness of Cauchy–Schwarz for distinct vectors of equal norm. If just one facet were stable, the polar simplex would therefore be a mono-unstable 0-skeleton with ten vertices. Corollary 6 requires at least eleven.

## Independent finite certificate

Here is a second way to finish after the displayed equivalence. Order the vectors by decreasing norm, breaking ties arbitrarily. If only facet 0 is stable, each $i>0$ has some witness $p(i)$ with

$$
r_i\cdot(r_i-r_{p(i)})\le 0.
$$

Equality is included because a projection on the boundary of a facet fails the relative interior test. The witness has strictly larger norm, since $\|r_{p(i)}\|^2\ge\|r_i\|^2+\|r_i-r_{p(i)}\|^2$. Thus $p(i)<i$. These choices form a tree rooted at 0.

For each tree the checker finds positive integer weights $w_1,\ldots,w_9$ for which the quadratic form

$$
Q(x)=2\sum_{i=1}^{9}w_i x_i(x_i-x_{p(i)}),\qquad x_0=-\sum_{i=1}^9 x_i
$$

is positive definite in the nine free variables. Apply this to each Cartesian coordinate of the vectors and add. At least one coordinate gives a strictly positive value. Yet the sum is $2\sum_i w_i r_i\cdot(r_i-r_{p(i)})\le0$, a contradiction.

## Reproduce the Python check

Run `python3 verify.py` in this directory with `weights.txt` alongside it. Only the Python standard library is needed.

The checker enumerates all $9!=362{,}880$ parent assignments. Recursively sorting the child subtrees identifies the 719 distinct rooted tree shapes. This preserves the quadratic form up to permutation of variables and corresponding weights. For each shape, the checker tests the supplied vectors until one works. Each elimination step requires a positive pivot and replaces the trailing block by the pivot times its Schur complement. This preserves positive definiteness in both directions and uses only integers.

The 152 weight vectors were found using numerical semidefinite optimization, rounding and reuse across trees. Their correctness is checked from scratch, independently of the optimizer.

## Check the Lean proof

Run `./check.sh` from the directory containing this file. It uses Python 3, Lean 4.33.1 and Mathlib at commit `0df444a360eaa60ab8c11dca51a86af692955474`. On a new machine with Elan installed, the first run needs network access to fetch the pinned toolchain and dependencies. The check compiles the bundled proof with Mathlib as its only import, audits the axioms of `main` and replays the declarations using Lean's kernel.

The Lean argument verifies the finite obstruction directly. It does not import the 2023 theorem or require trust in Python, the numerical optimizer or an external data file.

1. `Geometry.lean` constructs the inverse of the augmented vertex map, derives the normal vectors and converts a failure of stability into a longer parent vector.
2. `Trees.lean` starts with any proposed unique stable facet. Among unassigned vectors choose one of maximum norm. Its strictly longer parent must already be assigned. This proves that every obstruction extends through the finite parent choices checked by the proof.
3. `generate.py` emits explicit relabelings and witnesses for all branches. Lean checks the left inverse and edge correspondence of every relabeling. At full size the labels give a bijection of all ten indices.
4. `Matrix.lean` and `Energy.lean` prove the positive-pivot criterion and the weighted quadratic identity. Lean evaluates the integer pivots for each leaf by kernel reduction. The last steps appear in `Main.lean`.

To regenerate the standalone proof in `physics/proofs/` from the editable sources, run `python3 bundle.py`. Then run `./check.sh` to verify it.
