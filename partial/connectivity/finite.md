# Verification of two stronger bounds through nine vertices

See the [chain theorem](chains.md) for definitions. The computation here proves condition (1) for four distinct marks on at most nine vertices. Edges between terminals are allowed. A separate [three-mark comparison](overlap.md) covers tests sharing a vertex on graphs of any size.

## Coefficients

Put $r(S)=|V|-k(S)$ and $z^S=\prod_{e\in S}z_e$. Dividing all weights by $q^{|V|}$ gives $x^{r(S)}z^S$ with $x=1/q$. Set $u=1-1/x$ and take two copies. For each end test with success probability $a$ we want both
$$
 Z^2(c-aj)\ge0,\qquad x Z^2(2j-u(c+aj))\ge0,
$$
where $Z$ is the single-copy total. Write $X,Y$ for connection indicators and $M$ for the crossing indicator. For two configurations indexed by 1,2 define
$$
 D=(X_1-X_2)(Y_1-Y_2),\quad W=M_1+M_2,\quad T=X_1M_2+X_2M_1.
$$
After symmetrizing and omitting a positive common factor $1/2$, the two polynomials have respective summands
$$
 D-T,\qquad x(2W-D-T)+D+T
$$
times the product of the two weights. Interchanging $X,Y$ tests the other end.

For squarefree activity monomials, colour the selected edges red or blue according to their copy. An edge absent from the monomial is deleted from both copies. No edges are shared. For every graph $H$ tested, all coefficients after $x=1+y$ are nonnegative. Every smaller simple graph with four distinct marked vertices is included by adding isolated hidden vertices, which preserves ranks.

For the other monomials, group by the exact set of edges $D_2$ with exponent two. Contract all of $D_2$ and factor out its squared activity monomial and $x^{2r(D_2)}$. Connectivity and the exact crossed-partition event on the original labels are read after the identifications. Reduce loops and parallel edges in each remaining squarefree coefficient, including those with three distinct marks. A loop gives a factor two. For a bundle of $h$ parallel edges, the two monochromatic choices give the polynomial for a single edge. The $2^h-2$ split choices each force a contraction in both copies, give a factor $x^2$ and reduce the vertex count. Continue until the graph is simple, even if further marks have become identified. All extracted powers of $x$ have nonnegative coefficients in $y=x-1$. Since $y>0$ and all activities are positive, coefficientwise nonnegativity proves both inequalities.

### Contracted marks

If either tested pair collapses to one point, its connection is constant and $M=0$ in both copies. If the two tests now use the same pair of distinct vertices, then $M=1-X$ and $D=T\le W$ termwise. Both formulas have the required sign. In the remaining case the tests share just one endpoint. Write them as $uv,uw$. Then $M$ indicates that $v,w$ are connected and $u$ is separate. There are at most eight vertices since a contraction was necessary. If $u,v,w$ lie in different connected components of the support graph, a missing path from $u$ to either other mark makes $D$ zero. If $M$ is possible despite this, both tests are constantly zero, and $T$ vanishes as well. If the three vertices lie in one component, the others factor as sums of positive powers of $x$.

The [shared-mark checker](shared.cpp) uses the connected representatives for orders 3 through 8. It verifies both expressions for every ordered triple. The [log](audit.txt) records zero failures. This verifies the actual squarefree coefficients needed after contracting a prescribed set of doubled edges. A bound for the full covariance on the contracted graph alone would not have sufficed.

## Enumeration

The [generator](census.py) enumerates a ten-bit graph on five unmarked vertices up to permutation, then multisets of four terminal neighbourhoods up to its automorphisms. Empty neighbourhoods are allowed. The [coverage checker](verify.py) independently enumerates the 120 permutations of the unmarked vertices. For each distinct orbit representative it counts automorphisms, including permutations of terminals with identical neighbourhoods. The orbit sizes under the group of order $5!4!$ sum to $\binom{30}{k}$ at each edge size $k$. The 508,140 orbits cover $2^{30}$ labelled graphs before the six terminal edges are added. See [the audit](audit.txt).

The [four-mark checker](both.cpp) tracks two partitions of the nine vertices, initially discrete. Assigning an edge to a colour joins its endpoints in that partition, increasing the rank exactly when two different blocks merge. If neither partition changes, one branch with twice the weight suffices. The sum of leaf multiplicities, including the pruned branches described below, is checked for each graph.

The program both.cpp aggregates a colouring by the two induced partitions of the four marks and the rank sum. There are 15 partitions, hence 120 unordered pairs of them. The program uses a six-bit mask in the order $ab,ac,ad,cd,db,bc$. A crossing has exactly the two bits of a complementary matching other than the tested matching. If every matching already has a pair connected in both colours, both $D$ and the crossing terms vanish permanently.

Each subset of the six possible terminal edges is then visited recursively. Assigning a new edge to a colour joins its endpoints in that partition, increasing the rank sum by one precisely if those endpoints were separate. Equal states are combined by adding their multiplicities. This suffices because the remaining edges touch only the four marks. If there are edges outside the terminal set, the first is fixed red, using colour symmetry. Otherwise both colour orders are retained throughout. This only multiplies the coefficients by a positive constant. The program checks the shifted coefficients for both margins, all matchings and both choices of tested end. A graph has at most 36 edges. With rank sum at most 16 the shifted coefficients and intermediate sums are bounded in magnitude by $2^{36}\cdot 10\cdot 2^{17}$, which fits signed 64-bit arithmetic.


## Checking the shared-mark inputs

For the three-mark check, the graph lists were generated by [vertex augmentation](graphs.py). The verifier checks each list without using the generator. It verifies simplicity and connectedness, sorts vertices by degree, and takes the minimum adjacency code over all permutations within tied degrees. Duplicate codes are rejected. The number of minimizing orders counts automorphisms, so each representative accounts for $n!/|\mathrm{Aut}|$ labelled graphs. For comparison the number of connected labelled graphs is obtained by subtracting disconnected graphs from $2^{\binom n2}$, classified by the size of the component of vertex zero. At eight vertices 11,117 representatives account for 251,548,592 labelled graphs.

The checker again fixes the first edge red and tracks two partitions. It aggregates identical final partition pairs and skips terms once both colours connect all vertices. There are at most $2^{27}$ colourings per graph after fixing the first edge, so unsigned 32-bit multiplicities suffice. Shifted sums fit signed 64-bit arithmetic by the same bound as above.
