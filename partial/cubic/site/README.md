# Site percolation on the cubic lattice

For [problem 61](https://lefttosolve.com/physics/p/cubic-lattice-site-percolation-threshold), the proposed lower bound is $0.26$. This exceeds the [published 0.2522 benchmark](https://arxiv.org/abs/2107.06272) in the catalogue. It is weaker than the separate bounds 0.263376 and 0.275908 reported by [Caleb Ashton](https://kaust-a-laut.github.io/). His [archived calculations](https://doi.org/10.5281/zenodo.23489793) are independent of this calculation and were not checked here. The upper endpoint $1/2$ follows from the Campanino–Russo theorem, discussed by [Grimmett](https://arxiv.org/abs/1604.04849). The exact value remains open.

## Why shortest paths suffice

Independently give each vertex a uniform random ordering of its six outgoing directions. For any reachable destination take the lexicographically first among the shortest open paths from the origin, using the local order at the first differing vertex. Every prefix is the preferred shortest path to its endpoint. A better prefix could be substituted, deleting any resulting cycles to get an even shorter path. An infinite cluster would give preferred paths of every length, since bounded balls are finite. It suffices to show that the expected number of preferred length-$n$ paths tends to zero.

For a fixed simple path $v_0,\ldots,v_n$, call $i$ a contact of $X$ if $v_i$ is adjacent to $X$. Contacts have the same parity. Two contacts $i<j$ with $j-i>2$ would give a shortcut through $X$ if both steps were available. For gap two and $X\ne v_{i+1}$, the alternative is equally short and disqualifies this path if preferred at $v_i$. In the cubic lattice each two-step segment of a simple path has at most one alternative midpoint. Thus all these tie comparisons use independent fair coins at distinct source vertices. They are also independent of percolation.

## Charging contacts to closed sites

A shortest open site path is induced. Any edge joining nonconsecutive vertices shortens it. The program rejects new sites with more than one previous neighbor in the window. Require the path sites open, paying $p$ per step and dropping the initial factor $p$ for an upper bound.

For each site $X$ outside the path, group its contacts into runs, starting a new run at a gap greater than four. Let $l_X$ count contacts in runs of size at least two. There are at most six contacts. The weight charged for this site is $q^{l_X/6}$ with $q=1-p$.

* If the contacts span more than two steps, $X$ must be closed. The actual probability $q$ is at most this weight.
* If two contacts have gap two and there are no others, the alternative via $X$ must be closed or lose the tie. Its probability of not defeating the path is $1-p/2\le q^{1/3}$ at the tested $p$. Here $l_X=2$.
* Otherwise a site with at most one contact has weight one.

Independence across sites and of the tie comparisons justifies multiplication. No on-path site contributes. In an induced path its only contacts are its predecessor and successor when present, and that site is the intervening midpoint already in the window.

The program increments the load at a new contact if the previous one was within four steps. It adds one more if this extends a singleton, determined by whether the preceding gap exceeded four. Two short gaps span at most eight steps, within the stored window. Hence the accumulated load is precisely $\sum_X l_X$. The step factor is $p q^{\mathrm{load}/6}$, rounded up by an integer sixth-power comparison. The checker verifies a strict inequality at update 9 with 18,442 states.

## Verification of the infinite sum

The finite graph stores at most nine recent directions. A proposed extension can see the ten preceding vertices. It rejects a repeated vertex within this window and applies the tests above. Thus all actual preferred paths are retained. The initial state is empty. Permuting axes and reflecting each axis to make its first use positive preserves all tests. `canon` applies these symmetries to the retained suffix. Each of the six possible steps gets its own slot, retaining multiplicities even when target states coincide.

Let $T$ sum the outgoing weighted transitions by target. For a fixed length, the expectation is bounded by the empty-state coordinate of $T^n\mathbf1$, since each path probability is bounded by its product of step weights. The program rounds every nonnegative weight upward to a multiple of $10^{-8}$ and checks for a positive integer vector $x$ with $Tx<x$ in every coordinate. The maximum coordinate ratio is then strictly below 1. Comparing $\mathbf1$ with a multiple of $x$ proves exponential decay. Monotonicity in $p$ yields the lower bound.

Use Python 3.12 and NumPy from `requirements.txt`. Run `python3 -I run.py` and optionally `python3 ../audit.py`. Weight rounding uses integer and rational operations. The array calculation bounds each product sum by $6\cdot10^8\cdot10^{10}$, leaving room for the ceiling offset in signed 64 bits. Every precondition is checked or follows from the construction. The floor of 1000 on candidate entries is only used during the search. The final strict comparison uses the unmodified upward-rounded product. The audit checks weight rounding with fractions and repeats the vector comparison using Python integers on the same graph.
