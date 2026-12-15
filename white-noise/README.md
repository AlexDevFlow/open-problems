# Problem 7 · A rank-four PPT counterexample

**No.** The state below is still entangled after adding the white noise specified in [Left to Solve problem 7](https://lefttosolve.com/physics/p/rank-four-ppt-white-noise). Its exact threshold for full separability is $1-1/\sqrt3$, about 42.265%. The proposed universal value was $1-1/\sqrt2$, about 29.289%.

## The state

Write $X,Y,Z$ for the usual Pauli matrices, with $Y_{01}=-i$. Define

$$
W = X^{\otimes 3}+Y^{\otimes 3}+Z^{\otimes 3},\qquad
\rho = \frac{I_8+W/\sqrt3}{8}.
$$

Each summand is a traceless Hermitian involution. Two different summands anticommute because interchanging them gives a minus sign on each of three qubits. Thus $W^2=3I_8$. Since its trace vanishes, its eigenvalues are $\sqrt3$ and $-\sqrt3$, each with multiplicity four. Hence $\rho$ is positive semidefinite with four eigenvalues $1/4$ and four zeros.

Partial transposition on any one qubit changes just the sign of the $Y^{\otimes 3}$ term. The square and trace are unchanged, so all three partial transposes are positive semidefinite.

## A witness for every product vector

For unit qubit vectors with Bloch vectors $a,b,c\in\mathbb R^3$, the expectation of $W$ in their product is

$$
\sum_{j=1}^3 a_j b_j c_j
\le \frac12 \sum_{j=1}^3 (a_j^2+b_j^2) = 1.
$$

Here $|c_j|\le1$ and the Bloch vectors have length one. By linearity this upper bound holds for every finite convex mixture of product projectors.

For the noisy state $\rho_\lambda=(1-\lambda)\rho+\lambda I_8/8$ the expectation is $(1-\lambda)\sqrt3$. At the proposed noise level it equals $\sqrt{3/2}>1$. This disproves the universal assertion and excludes every noise level below $1-1/\sqrt3$.

## Attainment for this example

At $\lambda=1-1/\sqrt3$ the mixture is

$$
\rho_\lambda = \frac13\sum_{P\in\{X,Y,Z\}}\frac{I_8+P^{\otimes3}}{8}.
$$

For each $P$, select the four tensor products of its two normalized eigenvectors whose eigenvalue signs multiply to $+1$. The sum of their projectors equals $(I_8+P^{\otimes3})/2$. Thus the displayed mixture uses twelve product projectors with weight $1/12$ each. Higher noise levels mix this with the fully separable maximally mixed state. This establishes the exact threshold for this example and a lower bound on the maximum over all rank-four PPT states.

## Scope, attribution and verification

The family and its separability criterion appear in [Cianciaruso, Bromley and Adesso, *Accessible quantification of multiparticle entanglement*](https://arxiv.org/abs/1507.01600), in particular the octahedron in Figure 2 and the discussion of the three-correlation family. The construction here specializes that family to equal positive correlations. [Qian and Zhang, Section 6](https://arxiv.org/abs/2611.24473) ask the broader optimization question. This note leaves the global maximum undetermined.

The self-contained [Lean proof](WhiteNoise.lean) defines the eight-dimensional complex matrices, all three coordinate partial transposes and full separability by finite convex combinations. Its theorem **WhiteNoise.main** proves the negation of the listed universal assertion. **below_threshold** proves the whole strict lower interval. The twelve-projector endpoint argument above is a written proof. No priority claim or external acceptance is implied.

Run **./check.sh** with Elan and Bash. The first run fetches the pinned dependencies. To reuse an existing trusted build, set LEAN_PROJECT_CACHE to the absolute path of a matching simplex-nine project with its local Elan installation. It compiles the source in a fresh directory, checks the axiom report and replays the generated module with leanchecker. See [the recorded output](audit.txt).

Prepared locally with OpenAI Codex.
