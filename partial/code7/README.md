# Seven-qubit distance-two codes have dimension at most 25

**Separate certificate for a known bound, pending review.** This is partial progress on [question 20](https://lefttosolve.com/physics/p/maximum-seven-qubit-distance-two-code). This argument leaves the maximum at 24 or 25. The two exact arithmetic checkers use Python integers and fractions. The derivation of the necessary conditions below has not been formalized in Lean.

[Rains, Theorems 2–4](https://arxiv.org/abs/quant-ph/9704043) gives the upper bound $80/3$, a complementary projection argument for pure codes at equality and a construction of dimension 24. [Anglès Munné and Huber, Section 3 and Table 1](https://arxiv.org/abs/2603.19901) describe cubic Pauli moment constraints and report an upper bound of 26. Here we also use the positive operator obtained by shifting a one-site complement by the length of the local Bloch vector. Its cost in the moment constraints can be bounded without assuming a pure code. We make no priority claim.

[Chucheng Xiang](https://doi.org/10.5281/zenodo.25004278) previously excluded rank 26, with [a Lean proof and exact certificates](https://github.com/xccElephant/quantum-code-7-25-2-lean). The certificate and checkers in this directory were developed separately. Our verification uses one separating linear form for the entire permitted range of biases. The upper bound itself is prior work.

## 1. Normalization and identities

For a distance-two code, every operator acting on a single qubit compresses to a scalar on the code subspace. This includes degenerate codes. It suffices to exclude a code projection $P$ of rank 26. Any 26-dimensional subspace of a larger code would inherit the compression equations. Write $\tau=\operatorname{Tr}/128$ and $p=\tau(P)=13/64$. Use the Hermitian Pauli tensor basis, orthonormal for $\tau$. Write $P_A$ for the part of $P$ supported on Pauli strings with support **exactly** $A\subseteq\{0,\ldots,6\}$. In particular $P_\varnothing=pI$. Put
$$
 z_k=\sum_{|A|=k}\tau(P_A^2).
$$
Then $z_k\ge0$, $z_0=p^2$, $\sum z_k=p$. For each site $i$ and each of its three nonidentity Pauli matrices $\sigma$, let $P\sigma P=c_\sigma P$, so $c_\sigma=\tau(P\sigma)/p$ is real. Put
$$
 v_i=\sum_{\sigma\text{ at }i}c_\sigma\sigma=P_{\{i\}}/p,
 \qquad \alpha_i=\sqrt{\sum_{\sigma\text{ at }i} c_\sigma^2}.
$$
Thus $z_1=p^2\sum_i\alpha_i^2$.

Two elementary relations are
$$
 \sum_{k=0}^7(21-4k)z_k=z_1/p,\qquad
 \sum_{k=0}^7(-1)^k z_k\ge0. \tag{1}
$$
For the first sum, evaluate $\sum_\sigma\tau(P\sigma P\sigma)$ over the 21 single-site Paulis by compression and by conjugation on the Pauli basis. For the second, the spin flip $Y^{\otimes7}\overline P Y^{\otimes7}$ is positive and multiplies each support of weight $k$ by $(-1)^k$. Its trace pairing with $P$ is nonnegative. It follows that
$$
 5p+z_1/p\ \ge\ 24(z_0+z_1)+16(z_2+z_3)+8(z_4+z_5)
$$
by subtracting twice the second sum from the left. Hence $z_1\le(5p-24p^2)/(24-1/p)<p^2/25$ and each $\alpha_i<1/5$.

Define $D_iP=\sum_{i\notin A}P_A=I_i\otimes\operatorname{Tr}_i(P)/2$ (placing qubit $i$ first). Let $S_i=4D_iP$. The crucial relations are
$$
 S_iP=(I+v_i)P,\qquad Q_i=(1+\alpha_i)I-S_i\succeq0,\qquad
 \tau((D_iP)^2)=p(1+\alpha_i^2)/4. \tag{2}
$$
To prove them, diagonalize the single-qubit reduced density of $P/26$, whose eigenvalues are $(1\pm\alpha_i)/2$. For any isometry $V$ onto the code write $V=|0\rangle V_0+|1\rangle V_1$ in this basis. Since the compression property holds for every one-qubit matrix, $V_a^\dagger V_b=\delta_{ab}(1+(-1)^a\alpha_i)I/2$. Consequently $2\operatorname{Tr}_i P=2\sum_a V_a V_a^\dagger$ acts by $1+(-1)^a\alpha_i$ on the two orthogonal images of dimension 26 and by zero on their orthogonal complement. This proves all of (2) including the trace normalization. The identities hold in the original basis as well.

## 2. Variables and linear constraints

Take expectations over uniform site relabellings. Also allow independent permutations of the three Pauli axes at each site via one-qubit unitaries, with harmless signs to preserve orientation. The same relabelling and axes are used in each factor of a product. In the following formulas 0 denotes the distinguished site.

Write
$$
 x(A,B,C)=\mathbb E\,\operatorname{Re}\tau(P_A P_B P_C).
$$
This is symmetric in its three arguments by cyclicity and conjugation. Trace orthogonality leaves only
$$
 C=(A\triangle B)\cup R,\quad R\subseteq A\cap B,\quad |R|\text{ even}.
$$
At a site occurring twice the letters must agree. At a site occurring three times the three nonidentity letters must be different and give a purely imaginary local trace. This explains the even condition. For surviving triples, the sorted sizes and $r=|R|$ determine the orbit, since the numbers of sites in exactly each pair are determined. There are 56 entries. In the checker the keys are $(a+b+r,a+c+r,b+c+r,r)$ for $0\le a\le b\le c$ and $a+b+c+r\le7$. Write $d_k=x(\varnothing,A,A)$ for $|A|=k$ and $G(A,B)=\sum_C x(A,B,C)$. Thus $z_k=\binom7k d_k/p$.

The 25 equalities in order are $d_0=p^3$, normalization of $z$, the first part of (1), followed by
$$
 \sum_B G(A,B)=d_{|A|}/p,\qquad
 4\sum_{0\notin B}G(A,B)=d_{|A|}/p+G(A,\{0\})/p. \tag{3}
$$
These follow by pairing $P_A$ with $P^2=P$ and with the first identity in (2), respectively. The first is used once for each size. The second is used for each membership status of site 0 and each size on the other six sites.

For $A$ of size $j$ missing site 0, define seven further variables $h_j=\mathbb E[\alpha_0\,\tau(P_A^2)]$. Then $a_*=\mathbb E\alpha_0=h_0/p^2$ and $b_*=\mathbb E\alpha_0^2=d_1/p^3$. The 18 nonnegative expressions in order are the eight $d_k$, the second sum in (1), the seven $h_j$, and
$$
 b_*-2u a_*+u^2,\qquad \frac{p}{4}(a_*+b_*/5)-\sum_{j=0}^6\binom6j h_j,\qquad u=7/200. \tag{4}
$$
The first is the mean of a square. The last uses (2) multiplied by $\alpha_0$ and the inequality $\alpha_0^3\le\alpha_0^2/5$.

## 3. Ten positive semidefinite matrices

For $T=P$ or $Q_0$ and any Hermitian $F$, $\operatorname{Re}\tau(F^2 T)\ge0$. Use $F=\sum_A f_A P_A$ with any real coefficients. For $Q_0$ restrict $A$ to sets missing site 0. The expected forms have respective entries
$$
 G(A,B),\qquad \mathbf1_{A=B}(d_{|A|}/p+h_{|A|})-4G(A,B).
$$
In the second formula $C$ necessarily misses 0. All the indicated choices of $f_A$ are permitted, even though the support components themselves depend on the sampled relabelling.

We also use a variant with site 1 required in both $A$ and $B$. Before forming $F$, multiply each Pauli coefficient by the entry of $(1,-1,0)$ corresponding to its axis at site 1. Scale the quadratic form by $3/2$. Uniformly averaging the axes preserves the terms where the two letters agree, since the mean of the three squared multipliers is $2/3$. When they differ the mean product is $-1/3$. The signs in the axis relabellings cancel because the trace of the original product is invariant under the simultaneous unitary conjugation. Thus the same formulas apply with each contribution $x(A,B,C)$ to $G(A,B)$ multiplied by $-1/2$ if $1\in R$, and by 1 otherwise. For $k=|A\cap B|$ the average multiplier at fixed $r$ is $1-3r/(2k)$. The diagonal term coming from $(1+\alpha_0)I$ is unchanged.

For the first eight matrices use the ordinary forms, first $P$ then $Q_0$, for each $q=0,1,2,3$. On sites $1,\ldots,2q$ group consecutive pairs. Retain only supports choosing one site of each pair. A column is specified by the membership bit of 0, then the number of unpaired sites chosen among the remaining six. Its entries on those supports are $(-1)^{\#\text{ first members chosen}}$, zero elsewhere. For the last two matrices use the variant with site 1, no pairs, and the column index counts other sites among 2 through 6 for each membership bit of 0. All these restrictions simply choose subspaces of coefficient vectors. No sufficiency or completeness of the matrix tests is needed.

## 4. Exact separation

[dual.json](dual.json) contains signed rational weights for the equalities, nonnegative rational weights for the inequalities and lists of rational vectors for the ten matrices. Each stored number has common denominator $10^{14}$, except the denominator itself. Add each equality and nonnegative expression with its weight, and add $u^\top M u$ for every vector of each matrix. This yields a linear form that must be nonnegative for a code.

Each variable has absolute value at most 16. Indeed $\tau(P_A^2)\le p$ and $\|P_B\|_{\rm op}\le\sqrt{128p}$, so normalized Hilbert–Schmidt Cauchy–Schwarz bounds the triple by $p\sqrt{128p}$, and the bound on each $h_j$ is immediate. The checkers prove that the constant term plus 16 times the sum of absolute nonconstant coefficients is strictly below $-99/100$. This contradiction excludes rank 26.

## Reproduction and limitations

Use Python 3.10 or later with the standard library and assertions enabled. From the repository root run

```sh
cd partial/code7
python3 -I certificate.py
python3 -I replay.py
```

[certificate.py](certificate.py) groups matrix contributions by intersection size. [replay.py](replay.py) explicitly enumerates the support pairs and the allowed third supports without importing the first checker. They share the same [rational certificate](dual.json) and the mathematical reduction above. No optimization software is required. The first checker converts two diagnostic values to floats for display only. Both enforce the strict rational margin $99/100$. See [the recorded output](audit.txt) for the exact fractions.

These checks verify the finite separating inequality. The derivation of the necessary conditions is a written argument and the checkers do not establish existence or nonexistence in dimension 25. This package makes no claim of formal verification or acceptance by Left to Solve.
