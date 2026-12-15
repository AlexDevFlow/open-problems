# Oriented bond percolation on the square lattice

For [problem 37](https://lefttosolve.com/physics/p/oriented-bond-percolation-threshold-square-lattice) the proposed lower bound is $p_c\ge 6387/10000=0.6387$. The other endpoint $2/3$ is the [Liggett bound](https://doi.org/10.1214/aoap/1177004698) as cited by [Garet and Marchand](https://arxiv.org/abs/1807.05736). This improves on the lower benchmark 0.636893 in the catalogue, from [Couronné](https://arxiv.org/abs/2308.11259). The exact threshold remains open.

Use Python 3.12 and NumPy as in `requirements.txt`. Run `python3 -I run.py` for the certificate. Run `python3 check.py` for a separate rational enumeration on smaller windows.

## A process containing the true cluster

Use space-time coordinates in which edges go from $(x,t)$ to $(x\pm1,t+1)$. Start from the occupied half-line of even sites up to zero. At each step take all open directed children and then fill all sites of the new parity more than $2K$ behind the new rightmost site. With $K=20$, the resulting occupied set contains every site reachable from the origin, by induction with the same bond variables.

Let $R$ be its right edge. Record bits $n_i$ of occupancy at $R-2i$, where $n_0=1$, the state is $(n_1,\ldots,n_K)$, and $n_i=1$ for $i>K$. Put $n_{-1}=0$. Candidate child $j\ge0$ at $R+1-2j$ fails with probability

$$
f_j=(1-p)^{n_{j-1}+n_j}.
$$

Conditional on the current state the candidates are independent because they use distinct bonds. The first success $J$ gives displacement $1-2J$. The next state comprises the following $K$ success indicators. The infinite filled tail implies $J$ is finite almost surely with uniformly bounded second moment.

## Computing a drift inequality

For a vector $v$ on the $2^K$ states, let $A(n_j,\ldots,n_{j+K})$ be the expected value of $v$ on candidates $j+1,\ldots,j+K$. This is independent of whether $j$ succeeds. To compute all such values, `means` integrates out the last output bit first. For consecutive input bits $z,w$ the new entry combines the two possible outputs with failure weight $(1-p)^{z+w}$. The retained suffix starts with $z$, which is needed for the next combination. Repeating this contraction $K$ times gives $A$ for all $(K+1)$-bit inputs.

Let $F_j$ be the conditional expectation of the future potential minus two per further failure when the search starts at candidate $j$. For $j=K+2$ and beyond, put $q=1-p$. The geometric tail gives

$$
F_{K+2}=A(1,\ldots,1)-2q^2/(1-q^2).
$$

For earlier $j$, backward conditioning yields

$$
F_j=f_j(F_{j+1}-2)+(1-f_j)A(n_j,\ldots,n_{j+K}).
$$

The result of `step` is an upper enclosure of $1+F_0$. Index bits are ordered most significant first. At step $j$ the table is indexed by $n_{j-1},\ldots,n_K$. The stride in `val` fixes the last $j$ inputs of $A$ to ones. The two copies of the shorter table supply both possible values of $n_{j-1}$. The final step fixes $n_0=1$.

The search starts with $v=0$ and replaces it by the upper update minus its value on the fully occupied state. Only the final inequality matters. On update 94 the checker obtains, for every state $s$,

$$
\mathbb E[R'-R+v(s')\mid s]-v(s)\le-7/10^7 .
$$

## Why this excludes survival

Subtract the conditional means from the increments of $R+v$. The centered differences have uniformly bounded second moments, since the finite potential is bounded and the tail is geometric. Their partial sums divided by time converge to zero almost surely. Indeed, dividing each difference by its step number gives a martingale sum with summable variances, then Kronecker's lemma applies. Thus the right edge moves eventually to the left of the origin with negative linear speed in the limsup sense. Reflecting gives a second dominating process from the right half-line whose left edge eventually lies to the right of the origin. Both conclusions hold simultaneously almost surely on the same bonds. No reachable site can then remain. Monotonicity in $p$ gives the lower bound.

## Arithmetic

Potentials use integer units $10^{-7}$, probabilities use denominator $10^8$. Every convex combination is rounded toward positive infinity by ceiling division. The tail subtracts a floor. All intermediate updates are monotone in their potential arguments, so these one-sided errors remain safe. Starting magnitudes are checked at most $1000$ in physical units. At most 22 failures, the geometric correction of less than one, unit displacement and fewer than 50 rounding units put all intermediate magnitudes below $1100$. The largest weighted sums plus rounding offset are below $1100\cdot10^7\cdot10^8+10^8<2^{63}$. Subtractions and normalization also fit. `check.py` tests all inputs at widths 1 through 5 by explicit sums over complete output strings, including the geometric tail.
