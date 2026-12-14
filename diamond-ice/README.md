# Two bounds for cubic ice

For the diamond-lattice ice model, the configuration constant per vertex satisfies

$$
\boxed{1.50651803 \le w \le 1.52233639}.
$$

The residual entropy per molecule is $k_B\log w$. The exact value remains open. This is an AI-assisted argument with locally checked arithmetic, awaiting independent mathematical review.

The [Left to Solve problem](https://lefttosolve.com/physics/p/diamond-lattice-ice-residual-entropy) gives benchmarks of 1.5053744189 and 1.52769873835. This interval is about 29.14% narrower. The lower estimate counts circuits that can visit the same vertex twice. The upper estimate applies Cauchy–Schwarz in two perpendicular directions and counts the resulting configurations one layer at a time.

## Run the certificate

Use Python 3.12 with NumPy. From this directory run

```sh
python3 -m venv .venv
source .venv/bin/activate
python3 -m pip install -r requirements.txt
python3 -I run.py
```

[run.py](run.py) computes both endpoints from scratch. It prints a JSON object with the two rational endpoints in [claim.json](claim.json). The calculation uses no external data, network access or floating-point approximations. A local run took about 50 seconds and used less than 1 GB of memory. Performance depends on the machine.

## The model

At each vertex of the diamond lattice exactly two of four arrows must point in. Write $E(G)$ for the number of these orientations of a periodic box with $N$ vertices. We bound the limit of $E(G)^{1/N}$ as all dimensions grow. The lower estimate holds for sufficiently large boxes. The upper estimate also works by cutting boxes open and ignoring boundary effects of vanishing density.

A convenient description of the infinite graph takes the points $x$ of $\mathbb Z^4$ whose coordinate sum is 0 or 1. Each sum-zero point has four neighbors $x+e_i$, where the $e_i$ are the coordinate unit vectors. Translations by sum-zero vectors, coordinate permutations and $x\mapsto e_1-x$ give vertex transitivity and all permutations of the edges at a vertex.

## Lower bound from circuits

### Local pairings

Independently at each vertex choose a uniform pairing of its four incident edges. There are three choices. Following the pairs partitions the edges into $L$ unoriented circuits. Every edge occurs exactly once, but a circuit may pass through a vertex twice. A circuit records its cyclic sequence of edges up to reversal and rotation, so two different routes through the same edge set can be distinct.

Each pairing configuration gives $2^L$ compatible orientations by directing its circuits. Conversely, each Eulerian orientation allows two bijections from incoming to outgoing edges at each vertex. Counting pairs of configurations gives

$$
E(G)=(3/2)^N\,\mathbb E[2^L].
$$

Keep the set $\mathcal C$ of all possible circuits of length at most 26. Write $n_C$ for the length and $k_C$ for the number of distinct vertices. Each circuit forces exactly one pairing at each visited vertex, even if it visits twice. Its probability is $z_C=3^{-k_C}$.

A set of edge-disjoint circuits imposes consistent pairings. At any shared vertex the two prescribed edge pairs are complementary. The probability of seeing every circuit in the set is therefore $3^{-|\bigcup_C V(C)|}$, at least the product of their individual probabilities. Expanding $2^L$ as the number of subsets of realized circuits gives

$$
\mathbb E[2^L]\ge Z(1),\qquad
Z(t)=\sum_{S\subseteq\mathcal C\ \text{edge-disjoint}}\ \prod_{C\in S}t z_C.
$$

### Cost of excluding other circuits

Let $B_C$ contain all circuits sharing at least one edge with $C$, including $C$ itself. Let $Z_{-B_C}$ omit these circuits. For $0\le t\le1$, deleting the members of $B_C$ from each family gives the bound

$$
Z(t)\le Z_{-B_C}(t)\prod_{D\in B_C}(1+t z_D).
$$

Differentiating by distinguishing one selected circuit, and using $1+s\le e^s$, gives

$$
\frac{d}{dt}\log Z(t)
=\sum_C z_C\frac{Z_{-B_C}(t)}{Z(t)}
\ge\sum_C z_C\exp\left(-t\sum_{D\in B_C}z_D\right).
$$

To bound the exponent, put $q=N^{-1}\sum_C n_C z_C$. A **transition** is the unordered pair of edges used on one visit to a vertex. The total weight of visits at any vertex is $q$, with a double visit counted twice. Each of the six possible transitions has weight $q/6$ by symmetry. For large boxes the short circuits lift uniquely once a starting vertex is fixed, so these local counts agree with the infinite lattice even for boxes without coordinate symmetry.

Fix a transition of $C$. Four possible transitions share exactly one of its edges. The weight of such visits is $4q/6$. Every distinct circuit $D$ meeting $C$ in an edge contributes at least twice to this count summed over the visits of $C$. Indeed, if they share $r$ edges and $s$ transitions, the number of visit pairs sharing exactly one edge is $2r-2s$. The $2r$ common incidences count identical transitions twice. If $s=r>0$, every shared edge continues along the same route at both ends, forcing the entire circuits to coincide. Thus $s<r$ for distinct intersecting circuits.

It follows that

$$
\sum_{D\in B_C}z_D\le m_C:= z_C + n_C q/3.
$$

The cubic Taylor polynomial of $e^{-t m_C}$ is a lower bound for $t m_C\ge0$ by the sign of the fourth derivative. Integration from 0 to 1 gives

$$
\frac{\log Z(1)}{N}\ge P :=
\frac1N\sum_C z_C\left(1-\frac{m_C}{2}+\frac{m_C^2}{6}-\frac{m_C^3}{24}\right).
$$

The program checks $P>0$ and uses $w\ge(3/2)\sum_{j=0}^4 P^j/j!$. Discarded circuit families and both Taylor remainders only weaken the lower estimate.

### Counting the circuits

For each even $n$ from 6 through 26, `circuits` enumerates two edge-simple trails of length $n/2$ from zero. The first takes direction 0, the second direction 1. Join trails with equal endpoints and disjoint edge sets, reversing the second. Bit masks record edges and vertices separately. The union of the vertex masks has population $k_C$. There are no shorter circuits since the graph is simple and bipartite and a sum-zero displacement in four steps forces a repeated edge.

For each $k$ the count is multiplied by $12/(2n)$ to give circuits per lattice vertex. There are 12 ordered choices of the two edges at the root and $2n$ ways to mark and direct an unrooted circuit. Marking a visit counts both occurrences at a repeated vertex separately. Each marked directed circuit has a unique split into these two trails.

For example, the densities for lengths 6, 8 and 10 are 2, 3 and 24. At length 12 there are 94 simple circuits and 24 with 11 distinct vertices per lattice vertex. The simple counts agree with [Clisby's data in Guttmann and Jensen, Table 12](https://cpb-ap-se2.wpmucdn.com/blogs.unimelb.edu.au/dist/0/310/files/2019/09/appendixstandalone.pdf#page=13).

## Upper bound from two cuts

### Layer coordinates

Map the four positive steps in the graph above to

$$
(1,0,1),\quad(-1,0,1),\quad(0,1,-1),\quad(0,-1,-1)
$$

in coordinates $(u,v,z)$. This map is one-to-one on the two allowed coordinate sums since its kernel consists of multiples of $(1,1,1,1)$. For a fixed coordinate sum $s\in\{0,1\}$, the sums of the first and last pairs of original coordinates are $(s+z)/2$ and $(s-z)/2$, and their differences are $u,v$. Solving gives exactly this table.

| $z$ modulo 4 | $u$ parity | $v$ parity | Direction to next layer |
| --- | --- | --- | --- |
| 0 | even | even | $\pm u$ |
| 1 | odd | even | $\pm v$ |
| 2 | odd | odd | $\pm u$ |
| 3 | even | odd | $\pm v$ |

Each site connects to its four transverse neighbors, with the height changing by one. Mark an edge by 1 if it points from the sum-zero class to the sum-one class, and 0 otherwise. Exactly two incident bits at each vertex must be 1. This gives a common edge bit at both ends, useful when separating the lattice into pieces.

### Cauchy–Schwarz in each transverse direction

Take transverse periods $4a,4b$ with $a,b\ge2$ and height $4h$. There are $16abh$ vertices. First cut the $u$ direction into $a$ slabs of width 4. For fixed boundary bits the assignments inside different slabs are independent. If $T$ counts assignments of a single slab by its left and right boundary strings, joining the slabs counts $\operatorname{tr}(T^a)$ assignments. Translation by four makes all the slabs identical. Thus

$$
E(G)\le \|T\|_F^a .
$$

This follows by Cauchy–Schwarz on the trace and submultiplicativity of the Frobenius norm. The squared norm is the count on two copies of a slab with their corresponding left bits identified and their corresponding right bits identified. Each bit identification becomes an edge between the two corresponding vertices, with no change of height. The doubled graph still has period four in $v$.

Apply the same inequality to this doubled count, cutting $v$ into $b$ slabs of width 4. If $D_h$ is the count after the second doubling, then

$$
E(G)\le D_h^{ab/4},\qquad E(G)^{1/(16abh)}\le D_h^{1/(64h)}.
$$

For a box with free exterior half-edge bits, the sum of all entries replaces the trace at each cut. Cauchy–Schwarz with all-ones vectors then costs at most the boundary-string dimension per cut. A transverse cut includes only bonds whose endpoints are both in the height range. Its left and right string sizes agree by translation by four. The logarithms of the two dimension factors are $O(bh)$ and $O(h)$, respectively, and the second is multiplied by $a/2$ after the first cut.

At the top and bottom, some replicated bonds can be missing because a step would have led outside the height range. Drop the first and last four layers of the final doubled strip, leaving all newly exposed bits free. The removed sites contribute at most $6^{128}$ assignments. The remaining $4(h-2)$ layers have precisely the interior wiring below. Thus the logarithmic cost of the end corrections after taking the power $ab/4$ is $O(ab)$. All these surface terms vanish per vertex as $a,b,h$ grow.

This also gives the upper bound for periodic boxes in other conventional lattice coordinates. At fixed $a,b,h$, tile their interiors by such open boxes aligned at multiples of four, leaving a vanishing fraction of sites uncovered as the ambient dimensions tend to infinity. Dropping agreements across pieces increases the count, and uncovered sites have at most six choices each. Finally send $a,b,h$ to infinity.

### The doubled strip

Use transverse coordinates $(u,v,p,q)$ with $0\le u,v<4$ and $p,q\in\{0,1\}$ the two copy indices. Retain the parity table. A step crossing either $u$ boundary now flips $p$ at the same $u,v,z$. A step crossing either $v$ boundary flips $q$ at the same $u,v,z$. There are 16 sites in each layer. At height zero there are 24 incoming edges from below, 8 edges within the layer and 24 outgoing edges to the next layer.

The map

$$
(u,v,p,q,z)\mapsto(3-v,u,q,p,z+1)
$$

preserves this strip, rotating the two transverse directions and interchanging the copy indices. Its fourth power translates by four layers. Order outgoing edges by applying this map to the ordered incoming edges. With that convention the same nonnegative matrix $A$ counts assignments from one boundary to the next at every layer. Therefore $D_h=\operatorname{tr}(A^{4h})$ for periodic ends. For free ends one sums all entries of $A^{4h}$. It follows that $w\le\rho(A)^{1/16}$ by the matrix power growth formula for a fixed finite matrix.

### Exact inequality on all boundary states

The matrix would have $2^{24}$ rows and as many columns. `program` instead splits one layer into connected components of its eight internal edges, including isolated vertices. For each component `local_matrix` enumerates every assignment on the incident bits, retaining exactly two ones at each vertex. Rows index incoming bits, columns outgoing bits. Summing over the internal bits gives the local matrix. Components share no bits within the layer.

`advance` multiplies a row vector by $A$. For each component it permutes tensor axes so its incoming bits are last, multiplies by the local matrix, and replaces those bits with its outgoing ones. A final permutation puts all outgoing bits in the rotated order. The first bit of each index is the most significant.

Start with a constant row vector $x_0=2^{44}\mathbf 1$ and set $x_{j+1}=\lceil x_j A/1024\rceil$ componentwise. For $x=x_{18}$ the checker verifies all $2^{24}$ inequalities

$$
xA\le \frac{8320895}{10000}x,\qquad
\frac{8320895}{10000}\le (1.52233639)^{16}.
$$

Some entries of $x$ vanish. To justify the bound in this case, observe that $x\ge 1024^{-18}x_0 A^{18}$. For any nonnegative integer $m$ this gives

$$
x_0 A^{18+m}\le 1024^{18}xA^m
\le 1024^{18}(8320895/10000)^m x .
$$

Since $x_0$ is strictly positive, this bounds the sum of **all** entries of the powers, including contributions from any reducible blocks. This proves the claimed upper bound without dividing by any vector entry.

All local matrices are small integer counts. Each has at most 12 incident bits to enumerate, so even summing all its entries fits in signed 64 bits. Before every matrix product the checker bounds each result by the current maximum times the largest column sum, using Python integers. All summands are nonnegative, so the same bound covers intermediate sums. Separate checks cover the ceiling addition and final multiplication. The comparison uses $832x+\lfloor895x/10000\rfloor$ to avoid multiplying by the full numerator. The ceiling iterations only choose the vector. The final inequality is exact.

## Independent checks

With the virtual environment active and a C++17 compiler available, run

```sh
c++ -O3 -std=c++17 trails.cpp -o .venv/trails
.venv/trails | diff -u counts.txt -
python3 crosscheck.py
```

- [trails.cpp](trails.cpp) traverses whole circuits by depth-first search. It fixes the first two consecutive steps, uses the symmetry of the two remaining directions, and prunes when the Manhattan distance back exceeds the remaining length. It continues after a return to the origin if edges are still available. [counts.txt](counts.txt) records length, distinct vertices and rooted count with two steps fixed. The same factor $12/(2n)$ converts the counts to densities. The Python check compares all these densities to the split-trail enumeration.
- [crosscheck.py](crosscheck.py) unfolds the four copies onto an $8\times8$ torus. It directly enumerates internal bits and completes the incoming bits for 130 selected outgoing columns on a seeded test vector. This samples the wiring independently. The certificate itself checks the transfer inequality on every state.

## Related work

[Srimani, Verstraëte and Yang](https://arxiv.org/abs/2611.29726) derive a cycle-based lower bound for regular graphs and evaluate it on the diamond lattice. [Chen and Ran, Appendix F](https://arxiv.org/pdf/2608.07613#page=18) use a replicated prism and a transfer inequality for the cubic upper bound. The argument here uses edge-simple circuits with repeated vertices on the lower side and successive transverse doublings on the upper side. Neither computation uses the numerical bounds from those papers as input.
