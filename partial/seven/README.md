# A conditional rank-seven overlap bound

**Partial result for [physics problem 1](https://lefttosolve.com/physics/p/stabilizer-renyi-entropy-schmidt-rank-seven).** We reduce a sufficient overlap inequality to two bounds on pairs of vectors. Of 210 coefficients in the argument, 205 are verified without these two extra bounds. The five remaining monomials vanish when the three largest Schmidt coefficients are equal, or when the second, third and fourth largest are equal. In those two cases the published geometric inequalities suffice.

The general pair bound is **not proved here** for dimensions above eight. This package contains a rational certificate for a combinatorial implication and a proof of the pair bounds in dimension eight using the published marginal identity. It does not contain a Lean proof.

**Related work.** [Open Quantum Problems E27](https://openquantumproblems.com/p/E27) records [Heming Xiao's separate rank-seven proof claim](https://doi.org/10.5281/zenodo.24421820) and [DaegeonKang's related 210-coefficient calculation for two three-qubit registers](https://github.com/jpbruneton/open_quantum_problems/issues/91). We have not verified those proofs. The certificates here were generated from the inequalities below. We make no priority claim.

## The overlap to be bounded

Use [Sierant, *Spectral geometry of nonlocal stabilizer entropy*, v2](https://arxiv.org/abs/2609.13106v2), especially Section V and Appendix C. Let $d=2^n$ with $n\ge3$, $q=4/d$, and let $\Pi_F$ be the antisymmetric stabilizer projector of Eq. (39). For an orthonormal frame $u_0,\ldots,u_6$ in $\mathbb C^d$ and each four-element subset $A$ of the labels $0,\ldots,6$, set

$$
x_A=\|\Pi_F u_A\|^2/q,
$$

where $u_A$ is the unit wedge of the indicated vectors in increasing order. For $t_0\ge\cdots\ge t_6\ge0$, write $t_A=\prod_{i\in A}t_i$. The desired overlap comparison is

$$
\sum_A t_A x_A\ \le\ \sum_{A\text{ with XOR zero}}t_A. \tag{1}
$$

The XOR on the right is bitwise addition modulo two of the four binary labels. Exactly seven of the 35 sets qualify. For the computational frame the corresponding $x_A$ are one and all others are zero, by Eq. (39).

For a positive semidefinite operator $C$ with this spectrum and eigenframe, the left side is $c_F(C)/q$ by expansion on the fourth exterior power, as in Eq. (47). To connect (1) with the purity question, take $t_i=\mu_i^2$ for the ordered Schmidt coefficients $\mu_i$. In Sierant's proof of Theorem 2, Proposition 2 and Theorem 7 give the first inequalities of Eq. (46) through rank seven, with equality at the ordered computational representative. Applying (1) to $C=N^2$ would give the remaining overlap comparison on each register. Corollary 1 then gives the desired purity comparison. This implication uses those results as inputs.

## Inequalities used by the certificate

Each row name in [dual.json](dual.json) records exactly which labels it uses. All sums range over the 35 four-sets, and every $x_A$ is nonnegative.

| Row | Sum | Upper bound | Number |
|---|---|---:|---:|
| `Tijk` | $\sum_{A\supseteq\{i,j,k\}} x_A$ | 1 | 35 |
| `Oij` | $\sum_{A\cap\{i,j\}=\varnothing} x_A$ | 1 | 21 |
| `Bij` | $\sum_{A\ni i,\ j\notin A} x_A$ | 2 | 42 |
| `P0j` | $\sum_{A\supseteq\{0,j\}} x_A$, for $j=1,2$ | 2 | 2 |

The first 98 rows follow from [Appendix C, Theorem 17 and Proposition 10](https://arxiv.org/pdf/2609.13106v2#page=34). The three-body marginal in Eq. (C40) gives the triple row by retaining only completions in this frame. For the other two families omit label $j$ and identify each four-set in the six remaining labels with its complementary edge. Edges incident to $i$ give the degree row `Oij`. Edges avoiding $i$ give the five-vertex bound `Bij`.

Only the two `P` rows require an extra hypothesis. For $d=8$ extend the frame by an eighth vector. Fix the two labels in the pair. Regard completions by two other labels as weighted edges on the remaining six vertices. Each vertex has weighted degree exactly one by the full three-body marginal. The total edge weight is three, and deleting the eighth vector removes weight one. Thus both pair rows hold with equality in this dimension.

For larger $d$ the 98 listed inequalities alone cannot prove even `P01`. The abstract vector giving weight $1/4$ to each four-set containing 0 and 1, and zero otherwise, passes all 98 but gives $10/4$ in that row. The checker verifies this example too. Whether a frame realizes such a violation is a separate geometric question.

## What the five coefficients cost

Put $t_7=0$, $\delta_j=t_{j-1}-t_j$ for $1\le j\le7$. Then $t_i=\sum_{j>i}\delta_j$ and each difference is nonnegative. Expanding each $t_A$ gives 210 possible degree-four monomials in seven variables. The key `1367`, for example, denotes $\delta_1\delta_3\delta_6\delta_7$.

For a monomial $m$, let $w_A$ denote its coefficient in $t_A$. The certificate gives nonnegative rational row multipliers. Their combination has coefficients at least $w_A$ for every $A$ and upper bound exactly $\sum_{A\text{ with XOR zero}}w_A$. Forty-five monomials have identically zero coefficient vectors. Of the 165 remaining combinations, only the following use any `P` rows.

| Monomial | Multiplier of `P01` | Multiplier of `P02` |
|---|---:|---:|
| `1277` | 1 | 0 |
| `1367` | 1 | 1 |
| `1377` | 1 | 1 |
| `2277` | 1 | 0 |
| `2377` | 1 | 0 |

In fact the certificate gives an inequality even without the pair hypothesis. Put $E_j=\sum_{A\supseteq\{0,j\}}x_A-2$. Keep the actual pair sums when bounding those five coefficients. Summing all monomials gives

$$
\sum_A t_A x_A-\sum_{A\text{ with XOR zero}}t_A
\le
\delta_2(\delta_1+\delta_2+\delta_3)\delta_7^2 E_1
+\delta_1\delta_3(\delta_6+\delta_7)\delta_7(E_1+E_2).
$$

Thus (1) follows if the indicated pair bounds hold. It also follows for arbitrary frames if $\delta_1=\delta_2=0$ or $\delta_2=\delta_3=0$, yielding the two spectral families above.

## Verify or regenerate

From the repository root run the exact checker using Python 3 and its standard library.

```sh
python3 -I partial/seven/check.py
```

[check.py](check.py) forms the rows, expands the products, checks the plane vector and the abstract example, and verifies every nonzero multiplier and the five-row table using rational arithmetic. It does not test the underlying projector inequalities numerically.

[generate.py](generate.py) is optional. It uses SciPy's linear programming interface to minimize the total weight of the two extra rows at the prescribed upper bound, then reconstructs rational multipliers. The saved certificate was generated with SciPy 1.18.1. Different solver versions can select different feasible combinations. To regenerate in a scratch copy of this folder with SciPy installed, run

```sh
python3 generate.py > dual.json
python3 -I check.py
```

Only the exact verification is used to establish the coefficient bounds.
