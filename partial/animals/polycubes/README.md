# Fixed polycubes

For [problem 52](https://lefttosolve.com/physics/p/polycube-growth-constant-cubic-lattice-animals), the proposed bound is $6.92311307<\lambda_3\le9.3835$. The lower bound uses the counts through size 19 attributed to [Luther and Mertens](https://doi.org/10.1088/1742-5468/2011/09/P09026) in [OEIS A001931](https://oeis.org/A001931). The upper bound is the published result of [Barequet and Shalah](https://arxiv.org/abs/1906.11447). The exact value remains open.

Accepting the additional counts at sizes 20–22 gives $7.06747489<\lambda_3$ by the same calculation. The separate audit checks this variant. The main claim uses only sizes 1–19.

## A join with three choices

Every animal is eligible. Layer the cubic lattice by the sum of the three coordinates. Each edge in the direction of increasing layer adds exactly one unit vector $e_j$. For direction $j$ order each layer by coordinate $j$ first, breaking ties by the full lexicographic order.

To join two animals, translate the second so its least point in its first layer equals the greatest point of the last layer of the first animal plus $e_j$, using this order. A crossing edge must increase coordinate $j$ by at least one, so it must have direction $e_j$. The ordering is translation invariant, so the two extreme points give the only such edge. The new seam is recognized by that single crossing edge and by checking both extreme-point conditions using its direction. Thus the join has $m=3$ choices, recorded by the geometry. The audit explicitly checks through size 7.

## Why finite counts give a lower bound

Count fixed animals up to translation, retaining rotations and reflections. Let $d_n$ count the eligible animals described above and let $b_n$ count eligible animals with no marked seam, meaning no boundary that satisfies the stated test. A seam separates two connected pieces since only one edge crosses it. Cutting or joining on one boundary leaves the test at every other boundary unchanged, because each test uses only the two adjacent layers. The eligibility conditions persist upon cutting and joining.

Consequently every eligible animal decomposes uniquely into an ordered sequence of pieces without seams, with one of $m$ identifiable choices at each join. Conversely any such sequence gives an eligible animal. Splitting at the first seam proves

$$
b_n=d_n-m\sum_{j=1}^{n-1}b_j d_{n-j}.
$$

Restricting each piece to size at most $N$ gives a subfamily with generating series

$$
\sum_{k\ge 1} m^{k-1}B_N(x)^k,\qquad B_N(x)=\sum_{j=1}^N b_jx^j .
$$

At $x=1/r$ the series diverges if $mB_N(1/r)>1$. Strict inequality also holds for some slightly larger $r$. The radius formula and the existence of the lattice-animal growth constant therefore imply $\lambda>r$. All arithmetic in `run.py` uses integers and exact rational numbers. The calculation assumes the cited counts. The separate audit re-enumerates small sizes.

Run `python3 -I run.py` in this directory. The additional test `python3 ../audit.py` independently grows all small animals by adding adjacent cells, removes translation duplicates, and identifies seams by inspecting edges. It also checks the polynomial comparison by clearing denominators and compares the output to `claim.json`.

## Count data and license

Sizes 1–19 are the inputs for the main bound. The optional calculation also uses size 20 from Stanley Dodds and sizes 21–22 from Phillip Thompson. The array `TOTAL[1:]` in [run.py](run.py) reproduces the corresponding terms of [The On-Line Encyclopedia of Integer Sequences, A001931](https://oeis.org/A001931), © OEIS Foundation Inc., under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). The counts retain their original values. A zero at index 0 allows indexing by size. This notice covers the count data.
