# Fixed polyiamonds

For [problem 54](https://lefttosolve.com/physics/p/growth-constant-polyiamonds-honeycomb-site-animals), the proposed interval is $2.86307360<\lambda_T\le3.58$. The lower estimate uses [Guttmann, Table 16.11](https://doi.org/10.1007/978-1-4020-9927-4), sizes 1–75 as listed in [OEIS A001420](https://oeis.org/A001420). The upper estimate is independent of every published count. The exact value remains open. See [Bui on concatenation](https://arxiv.org/abs/2304.10077) and [Bui on the earlier upper bound](https://arxiv.org/abs/2510.06806) for context.

## Lower estimate by endpoint types

Use the honeycomb graph with columns indexed by $x$ and levels $t$ in each column. Vertical neighbors have levels $t\pm1$. Even levels are type A, odd levels type B. The remaining edges join B at $(x,2y+1)$ to A at $(x+1,2y)$. Translations preserve type. Order by column and then level.

Let $W$ count animals whose minimum is B and maximum is A, using $x$ below as a formal size variable. A minimum of type A in any nonsingleton is a leaf whose only possible neighbor is B immediately above it. Likewise a maximum of type B is a leaf with its only neighbor immediately below. Removing the respective leaves leaves extrema of the opposite types. Conversely adding either or both leaves to a member of $W$ is unique and always possible. The exceptions are the two singletons and the vertical domino consisting of a minimum A and a maximum B. Thus for the total generating function $T$ and the eligible class $D$ with minimum A and maximum B,

$$
T=2x+x^2+(1+x)^2W,\qquad D=x^2(1+W).
$$

Join eligible animals by placing the minimum of the second across the horizontal intercolumn edge from the maximum of the first. All other B sites in the last column on the left are lower, and all other A sites in the first column on the right are higher. The join is unique, so $m=1$. Recognize a seam by this same extreme-point test. Cutting leaves a maximum B on the left and a minimum A on the right. The audit checks through size 10.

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

## Upper estimate by restricting discovery paths

Root each animal at a chosen cell and perform breadth-first discovery, using a fixed order on directions. On processing a vertex, discover **all** its still undiscovered occupied neighbors immediately and assign it as their parent. Record the resulting rooted tree with the actual outgoing edge slots. The tree and root location reconstruct the vertex set. Up to translations two possible root types suffice.

Each nonroot has two possible forward slots at turns of $+60$ and $-60$ degrees from its incoming edge. A vertex newly discovered on a path cannot be any strict ancestor of its parent, or a neighbor of any such ancestor. All occupied sites there were discovered by the time that ancestor finished processing. The parent itself is also excluded. Ignoring obstructions from other branches only enlarges the tree family.

For each nonroot keep the last 15 turns, or all turns if fewer, together with the edge just before those turns. Normalize the first edge to point east by rigid motion and identify mirror images by negating all turn signs. The graph's local continuation rules are invariant under these transformations. Starting the fragment at the origin, the six direction vectors in `V` are consecutive directions in a triangular basis. The three neighbors at a given step have directions of the same parity as the outgoing direction. The parity flips at every step.

For each of the two proposed turns, `legal` replays the fragment and that turn. It tests each destination against the vertices and their neighbors blocked by all prior steps, then blocks the current vertex and all three of its neighbors. This rejects only impossible paths. Trim the new turn sequence to the last 15 turns and normalize reflection. The empty sequence represents a single incoming edge. The transition list retains both slots when they give the same child state. Forgetting the orientation of a reflected state causes no loss because reflection bijects the possible slot assignments.

Let $Y_i$ include the empty choice or one subtree beginning in state $i$. For a size weight $x=1/3.58$, independent child choices give the recursion

$$
Y_i=1+x\prod_{j\text{ in row }i}Y_j .
$$

Starting all values at 1 counts bounded-height trees and then increasing the height exhausts all finite trees. An entrywise supersolution at least 1 bounds the iteration by monotonicity. Including roots gives the finite upper bound $2xY_{\emptyset}^3$ on the animal series. Its radius of convergence is therefore at least $1/3.58$.

`upper_check` finds 11,961 reachable states and rounds each update upward to the next multiple of $10^{-9}$, leaving exact multiples unchanged. After 873 iterations the array stabilizes with $Y_{\emptyset}=2.649885264$. The program separately checks every original row by clearing denominators. Only those final inequalities and the path argument are needed for the upper estimate.

## Count data and license

Václav Kotešovec prepared the [table of 75 counts](https://oeis.org/A001420/b001420.txt) from Table 16.11 of the volume edited by A. J. Guttmann. The array `TOTAL[1:]` in [run.py](run.py) reproduces the corresponding terms of [The On-Line Encyclopedia of Integer Sequences, A001420](https://oeis.org/A001420), © OEIS Foundation Inc., under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). The counts retain their original values. A zero at index 0 allows indexing by size. This notice covers the count data.
