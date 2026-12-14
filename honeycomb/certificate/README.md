# A rigorous interval for the honeycomb monomer-dimer entropy

For unit activities, counting all matchings and taking the natural logarithm per vertex, the result is

$$
0.5817003663795695659602684 \le h_{\rm hc}
\le 0.5817003663795695659623662 .
$$

The width is $2.0978\times10^{-21}$. The endpoints are exact decimal rationals. This fixes the rounded value to 20 decimal places. The interval narrows the one listed in the [problem](https://lefttosolve.com/physics/p/honeycomb-lattice-monomer-dimer-entropy) by a factor exceeding $1.48\times10^{12}$. The reference interval comes from [Abért, Csikvári and Hubai, Table 1](https://arxiv.org/pdf/1405.6740#page=15). Our enclosure is consistent with the estimate from [Li, Liu and Wang, Table 2](https://arxiv.org/pdf/2609.07899#page=7). The exact value remains open.

## Why two finite matrices bound the infinite lattice

Use zero-based indices for vertices. There are horizontal edges between consecutive columns and an edge from $(i,j)$ to $(i+1,j)$ when $i+j$ is even. Let $Z_{m,L}$ count matchings after taking both coordinates modulo $2m,L$, respectively, for $m\ge2$ and even $L\ge4$. Each added edge can at most double the number of matchings by erasing it from matchings containing it. Wrapping adds at most $2m+L/2$ edges, so when both lengths tend to infinity the entropy per vertex has the same limit as for free rectangles.

### View along the rows

At each seam between consecutive rows, the vertical edges selected by a matching are a subset of the $L/2$ available columns of one parity. Successive seams alternate parity. Index a row matrix $R_L$ by the two subsets, using odd columns on input and even columns on output. An entry counts matchings of the horizontal cycle after deleting those occupied vertices. In the next row the roles reverse, so the matrix is transposed. Summing over the periodic seam states counts each matching exactly once. Hence

$$
Z_{m,L}=\operatorname{tr} (R_L R_L^{\mathsf T})^m
       =\sum_i \lambda_i^m,\qquad \lambda_i\ge0.
$$

Put $\lambda=\max_i\lambda_i$. For $m\ge3$,

$$
 Z_{m,L}/Z_{m-1,L}\ \le\ \lambda\ \le\ Z_{m,L}^{1/m}.
$$

Also $0\le \log Z_{m,L}/(2mL)-\log\lambda/(2L)\le\log 2/(4m)$, by the dimension of $R_L$. Taking $m=L/2$ in this last estimate proves $\lim_{L\to\infty}\log\lambda/(2L)=h_{\rm hc}$, with even $L$. This step does not interchange two limits.

### View along the columns

A column state records which horizontal edges enter the column. The outgoing edges give its next state. For a pair of rows joined by a vertical edge, the incoming and outgoing masks must be disjoint. Both masks empty allow two choices for the vertical edge. Otherwise a disjoint pair gives one choice. In the order 00, 01, 10, 11 this gives

$$
 D=\begin{pmatrix}2&1&1&1\\1&0&1&0\\1&1&0&0\\1&0&0&0\end{pmatrix}.
$$

For even columns the transfer is $M=D^{\otimes m}$, and for odd columns it is $M'=S M S^{-1}$, with $S$ rotating a mask one position around the $2m$ rows. Let $T_m=SM$ and $r_m=\rho(T_m)$. Since $S^2$ commutes with $M$ and $M'$, we have $T_m^2=M'M S^2$. For $L$ divisible by $2m$,

$$
 \operatorname{tr} T_m^L=\operatorname{tr}(M'M)^{L/2}=Z_{m,L}.
$$

Every entry of $T_m^2$ is positive by using the empty intermediate mask. The Perron-Frobenius theorem for primitive matrices gives $\lim L^{-1}\log Z_{m,L}=\log r_m$ along this subsequence. Choose $L$ divisible by both $2m$ and $2(m-1)$ and apply the row inequalities at fixed $m$ to obtain

$$
 \frac{\log r_m-\log r_{m-1}}{2}
 \le h_{\rm hc} \le
 \frac{\log r_m}{2m}.
$$

The program uses $m=12$, hence heights 22 and 24. There is no assumption on a rate of convergence in strip height.

## How to verify

Run **python3 -I run.py** using Python 3.12 and NumPy. Only the script is needed. It has no network or data dependencies. The last line is an interval with exact string endpoints. The claimed interval includes one additional unit at the last decimal place on the lower side to include a separate implementation's enclosure as well.

### Perron bounds

The program makes a positive integer test vector $v$ by 40 applications with rescaling. No precision estimate is needed for this stage. It then computes a fresh, unscaled $a=T_m v$ and checks every component. For a positive vector, multiplying $\alpha v\le a\le\beta v$ by a positive left Perron vector gives $\alpha\le r_m\le\beta$. The program takes the smallest floor and the largest floor plus one of $2^{100}a_i/v_i$ over all states and divides by $2^{100}$. All these divisions are Python integer divisions. The minimum and maximum are taken over all $4^m$ states, including the empty mask.

### Integer safety and mask order

The three unsigned limbs of each input represent a value in base $b=2^{35}$ with the low limb first. Each limb must be less than $b$. The local update on $(p,q,r,s)$ produces $(p,p+q,p+r,2p+q+r+s)$, which is the output of $D$ in reversed order. Each update acts along a different base-four digit. Reversing all digit values is the single index permutation $i\mapsto 4^m-1-i$. The last reshape reverses the array index within each limb and interleaves its halves, implementing the correction followed by $S$.

Each local matrix has nonnegative entries and maximum row sum five. All intermediate terms are bounded by $5^m(b-1)$. Even after carrying during rescaling they are strictly below $5^m b\le5^{12}2^{35}<2^{64}$. Shifts that combine limbs are masked first. The final uncarried limbs can be recombined by integer addition because the updates are linear. The final multiplication itself is never rounded.

### Logarithms

For $z/2^{100}=2^k u$ with $1\le u<2$, use $k\log 2+\log u$. For either logarithm set $t=(u-1)/(u+1)$, using $t=1/3$ for $\log 2$. The sum of $2t^{2j+1}/(2j+1)$ from $j=0$ to $35$ is a lower bound. The remaining positive terms sum to at most $2t^{73}/(73(1-t^2))$ by the geometric series. All operations use exact fractions. The lower entropy bound subtracts the upper logarithm for height 22 from the lower logarithm for height 24. The upper entropy bound uses the upper logarithm for height 24. The final decimal conversions round outward.
