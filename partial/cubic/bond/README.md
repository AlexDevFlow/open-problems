# Bond percolation on the cubic lattice

For [problem 27](https://lefttosolve.com/physics/p/cubic-lattice-bond-percolation-threshold), the proposed lower bound is $0.2229$. This exceeds the catalogue target 0.2113 and the separate [0.22251 claim](https://github.com/whyihaveyou/cubic-bond-percolation-lower-bound) cited there. The upper endpoint 0.3472964 rounds up the triangular-lattice bound $2\sin(\pi/18)$ from [Yu and Wierman](https://doi.org/10.1017/jpr.2020.111). See also [Gomes, Pereira and Sanchis](https://arxiv.org/abs/2106.10388). The exact value remains open.

## Why shortest paths suffice

Independently give each vertex a uniform random ordering of its six outgoing directions. For any reachable destination take the lexicographically first among the shortest open paths from the origin, using the local order at the first differing vertex. Every prefix is the preferred shortest path to its endpoint. A better prefix could be substituted, deleting any resulting cycles to get an even shorter path. An infinite cluster would give preferred paths of every length, since bounded balls are finite. It suffices to show that the expected number of preferred length-$n$ paths tends to zero.

For a fixed simple path $v_0,\ldots,v_n$, call $i$ a contact of $X$ if $v_i$ is adjacent to $X$. Contacts have the same parity. Two contacts $i<j$ with $j-i>2$ would give a shortcut through $X$ if both steps were available. For gap two and $X\ne v_{i+1}$, the alternative is equally short and disqualifies this path if preferred at $v_i$. In the cubic lattice each two-step segment of a simple path has at most one alternative midpoint. Thus all these tie comparisons use independent fair coins at distinct source vertices. They are also independent of percolation.

## Two-step alternatives

Pay $p$ per path edge. A chord is an edge between nonconsecutive path vertices. All chords must be closed. Charge $q=1-p$ immediately for each chord spanning at most ten steps. Reserve longer chords for the argument below.

For an off-path site $X$, take consecutive contacts with gap at most ten. Each such pair uses the two incident bonds from the path to $X$. In order along the path require that these bonds are not both open with a winning alternative. The probability of winning if both are open is $c=1$ for gaps above two and $c=1/2$ for gap two. Use the factor

$$
g_c = 1-cp^2/(1+p).
$$

To see this upper bound, process pairs in order. The first bond of a pair is fresh or has been the last bond in just the immediately preceding test. Just before that preceding test, its own first bond had conditional open probability $u\le p$ by induction. Its second bond was fresh. Conditional on passing the preceding test of type $c'$, the latter bond is open with probability

$$
\frac{p(1-c'u)}{1-pc'u}\in[p/(1+p),p].
$$

The second bond of the current pair is independent and fresh. Thus the chance of failing the current test is at least $cp^2/(1+p)$. Gaps above ten need no test. Distinct off-path centers use disjoint bonds, independent of path edges and chords. The tie coins are independent as explained above.

## Centers that turn out to lie on the path

When adding $v_j$, for each adjacent $X$ absent from the ten preceding vertices, charge $g_c$ if there is a previous contact with $X$ in the window, using the last such contact. This exactly makes the off-path charges above. For an on-path center $X=v_h$ we must account for temporary charges.

When adding $v_h$ the program divides out all factors between consecutive contacts of $X$ among the preceding ten vertices. These factors were indeed charged, since $X$ was then still unvisited and the gaps were within ten. Every remaining charge for this center has a contact farther than ten steps from $h$. For an earlier charge this follows from the cancellation. A later charge is made only if $h$ is already outside the window. Thus each remaining charge can be assigned to an incident long chord.

At either endpoint of a long chord, the opposite endpoint is a contact in at most two consecutive pairs. Therefore at most four factors are assigned to a long chord. At the tested probability each factor is at least $1-p^2$, and the checker verifies $(1-p^2)^4\ge q$. The product of assigned factors is at least the probability of the required chord closure. This accounts for all on-path charges without any independence assumption about their two-step alternatives.

The signed exponents `bend` and `far` record new factors minus canceled ones. The exponent of $q$ counts earlier adjacent vertices except the predecessor. Negative exponents are evaluated exactly before the final weight is rounded upward. The checker verifies strict contraction at update 11 with 50,451 states.

## Verification of the infinite sum

The finite graph stores at most nine recent directions. A proposed extension can see the ten preceding vertices. It rejects a repeated vertex within this window and applies the tests above. Thus all actual preferred paths are retained. The initial state is empty. Permuting axes and reflecting each axis to make its first use positive preserves all tests. `canon` applies these symmetries to the retained suffix. Each of the six possible steps gets its own slot, retaining multiplicities even when target states coincide.

Let $T$ sum the outgoing weighted transitions by target. For a fixed length, the expectation is bounded by the empty-state coordinate of $T^n\mathbf1$, since each path probability is bounded by its product of step weights. The program rounds every nonnegative weight upward to a multiple of $10^{-8}$ and checks for a positive integer vector $x$ with $Tx<x$ in every coordinate. The maximum coordinate ratio is then strictly below 1. Comparing $\mathbf1$ with a multiple of $x$ proves exponential decay. Monotonicity in $p$ yields the lower bound.

Use Python 3.12 and NumPy from `requirements.txt`. Run `python3 -I run.py` and optionally `python3 ../audit.py`. Weight rounding uses integer and rational operations. The array calculation bounds each product sum by $6\cdot10^8\cdot10^{10}$, leaving room for the ceiling offset in signed 64 bits. Every precondition is checked or follows from the construction. The floor of 1000 on candidate entries is only used during the search. The final strict comparison uses the unmodified upward-rounded product. The audit checks weight rounding with fractions and repeats the vector comparison using Python integers on the same graph.
