# Fixed polyhexes

For [problem 53](https://lefttosolve.com/physics/p/growth-constant-polyhexes-triangular-lattice-site-animals), the proposed interval is $4.93028961<\lambda_H\le5.9047$. The lower estimate uses [Guttmann, Table 16.9](https://doi.org/10.1007/978-1-4020-9927-4), sizes 1–46 as tabulated in [OEIS A001207](https://oeis.org/A001207). The upper estimate is from [Vöge and Guttmann](https://doi.org/10.1016/S0304-3975(03)00229-9). The exact value remains open.

## A join with two choices

Every animal is eligible. Use triangular lattice steps $(1,0),(1,1),(0,1)$ and their negatives. Layers are columns of constant first coordinate. Place the first column of the second animal immediately to the right of the last column of the first.

* Align the lowest point on the left with the highest point on the right at equal heights. A crossing edge cannot decrease height, hence it must join these two points horizontally.
* Place the lowest point on the right one unit above the highest point on the left. A crossing edge can rise at most one unit, hence it must join these two points diagonally.

A seam is a boundary satisfying either of these extreme-height tests. Both joins have a unique crossing edge, whose direction recovers the choice. Thus $m=2$. The audit checks through size 8.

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

Václav Kotešovec prepared the [table of 46 counts](https://oeis.org/A001207/b001207.txt) from Table 16.9 of the volume edited by A. J. Guttmann. The array `TOTAL[1:]` in [run.py](run.py) reproduces the corresponding terms of [The On-Line Encyclopedia of Integer Sequences, A001207](https://oeis.org/A001207), © OEIS Foundation Inc., under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). The counts retain their original values. A zero at index 0 allows indexing by size. This notice covers the count data.
