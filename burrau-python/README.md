# Permanent escape in Burrau's Pythagorean three-body problem

**Proposed computer-assisted proof, for local review.** This note addresses all three assertions in [problem 28](https://lefttosolve.com/physics/p/pythagorean-three-body-problem-escape-proof). The numerical trajectory reported by [Szebehely and Peters (1967)](https://adsabs.harvard.edu/pdf/1967AJ.....72..876S) motivates the question. No tabulated orbital data enter the proof.

## Statement and certificate

In the plane use Newtonian gravity with $G=1$, masses $(3,4,5)$, initial positions $(1,3),(-2,-1),(1,-1)$ in that order, and all velocities zero. Write

$$
C=\frac{4q_2+5q_3}{9},\quad X=q_1-C,\quad R=|X|,\quad
Y=q_3-q_2,\quad r=|Y|,\quad J=\det(Y,\dot Y).
$$

The result to prove is global forward existence without collisions, $R\to\infty$ and a bounded $r$. The finite calculation needs to establish only the following lemma.

**Finite lemma.** The exact solution exists without collisions up to a time $T\ge62$ at which

$$
R>8,\qquad \dot R>13/5,\qquad 0<r<2,\qquad J<-3/10.
$$

Run `python3 -I run.py` with Python 3.12 and NumPy. The calculation starts at time zero with no trajectory input. Its last line matches the exact claim in claim.json and reports the singleton interval [1,1] only after the terminal checks pass. The program uses a Taylor model in physical time with step sizes adapted to pair separation. It handles close encounters directly without a Levi-Civita coordinate change. All error estimates are for the unregularized differential equation.

### Recorded computation

The recorded run reached $T=17044681878009/274877906944$ (about 62.00819) in 2,554 steps, using 144.53 CPU seconds on the local machine with Python 3.12.13 and NumPy 2.5.5. The program ran in isolated Python mode. It has not been tested on the problem site's server. Its terminal intervals, rounded outwards, are

| Quantity | Lower | Upper |
| --- | ---: | ---: |
| $R^2$ | 77.85378525 | 77.85378526 |
| $r^2$ | 1.14438372 | 1.14438373 |
| $X\cdot\dot X$ | 24.02134102 | 24.02134103 |
| $J$ | −0.33572123 | −0.33572122 |

Here $\dot R=X\cdot\dot X/R$. The terminal test also checks consistency with the conserved energy, total momentum, angular momentum and center of mass. It is the integration below that validates the trajectory.

## From the finite lemma to all future times

The center of mass is fixed at zero. The initial separations are $5,4,3$ for pairs $12,13,23$ respectively. The conserved energy in the above coordinates is

$$
-\frac{769}{60}=\frac98|\dot X|^2+\frac{10}{9}|\dot Y|^2
-\frac{12}{|q_1-q_2|}-\frac{15}{|q_1-q_3|}-\frac{20}{r}.
$$

Work on the maximal interval from $T$ on which the motion is collision-free, $\dot R>3/2$ and $r<2$. The full segment between the two heavier bodies is inside the ball of radius 2 about $C$. Its distance from $q_1$ is at least $R-2$. In particular $R>8+(3/2)(t-T)$.

The acceleration of $q_1$ has norm at most $9/(R-2)^2$. Since $\ddot X=(4/3)\ddot q_1$, differentiating the radial distance gives $\ddot R\ge-12/(R-2)^2$. Multiply by $2\dot R>0$ and integrate to get

$$
\dot R(t)^2\ge\dot R(T)^2-\frac{24}{R(T)-2}+\frac{24}{R(t)-2}>
\frac{169}{25}-4=\frac{69}{25}>\frac94 .
$$

At a first boundary with $r=2$, the energy would be at least

$$
\frac98\frac94-10-\frac{27}{6}=-\frac{383}{32}>-\frac{769}{60},
$$

a contradiction. The same strict margin excludes approach to this boundary.

The derivative of the force map $u\mapsto u/|u|^3$ has Euclidean operator norm $2/|u|^3$ (radial eigenvalue $-2/|u|^3$, tangential eigenvalue $1/|u|^3$). The mutual force in $\ddot Y$ is parallel to $Y$ and has zero torque. Along the segment just considered, the difference between the two accelerations caused by mass 3 is at most $6r/(R-2)^3$. Consequently

$$
|J(t)-J(T)|\le \int_T^t \frac{6r^2}{(R-2)^3}\,ds
<\int_0^\infty \frac{24}{(6+3s/2)^3}\,ds=\frac29 .
$$

Thus $|J|>7/90$. The energy identity implies $(10/9)|\dot Y|^2\le20/r$ because $-769/60+27/6<0$. Hence $J^2\le18r$ and

$$
r>\frac{(7/90)^2}{18} .
$$

All three separations are now bounded away from zero. Energy bounds all velocities, so on any bounded time interval all positions also remain bounded. Ordinary continuation for the smooth force field excludes a finite maximal time. The inequalities hold forever, proving the three assertions.

## Exact validation of the finite lemma

All vector estimates use the maximum over bodies of the Euclidean norm in the plane. Time ticks have denominator $B=2^{40}$. A floating estimate only proposes the integer step $h$. The program checks $0<h<B$ and uses the exact step $\eta=h/B$. Other floating-point values appear only in diagnostics. Matrix arithmetic uses NumPy object arrays of arbitrary-precision Python integers. All comparisons used in the proof are integer or rational comparisons.

The spatial scale is $H=2^p$, initially $p=735$. Stored positions, physical velocities, their polynomial coefficients, error radii and perturbation matrices represent integers divided by $H$. A separate scale $S=2^{80}$ is used for the normalized acceleration Jacobian. Every step uses $p>154$. In the explanation below, symbols for errors and polynomials denote physical values unless stated otherwise.

### Polynomial construction

Use normalized time $\tau\in[0,1]$. Each position polynomial $Q_i$ has degree $N+1$, starts at its stored center and has first coefficient $\eta$ times its velocity center rounded down coordinatewise. For the cyclic pairs $(1,2),(2,3),(3,1)$ put $D=Q_k-Q_j$. For each pair maintain polynomials $z,g$ of degree $N-1$ representing squared separation and inverse cubed separation. Subscripts below denote coefficients in increasing powers of $\tau$.

1. For $0\le n<N$ take $z_n$ equal to the coefficient of $D\cdot D$ rounded down to the grid. The convolution doubles the off-diagonal terms and includes the middle square once.
2. Set $g_0$ to $z_0^{-3/2}$ rounded down (integer square root after division). For $1\le n<N$ compute, rounding down,

$$
 g_n=-\frac{\sum_{i=1}^n (2n+i)z_i g_{n-i}}{2n z_0}.
$$

This is the coefficient recurrence of $2zg'+3z'g=0$.

3. Take the coefficient of degree $n$ in $\eta^2 D g$, divide by $(n+1)(n+2)$ and round on the grid. The implementation floors both the shift and the small integer division, so the error is at most $2/H$ per coordinate. Add the result multiplied by $m_k$ to $(Q_j)_{n+2}$ and subtract it multiplied by $m_j$ from $(Q_k)_{n+2}$.

The code stops adding terms when several coefficients are small. This is solely an order selection heuristic. The next bounds verify the resulting finite polynomials.

### Bounding the full residual

For polynomials $A,B$ let the tail be $\sum_{i+j\ge N}|A_i||B_j|$. The routine `tail` bounds it using descending suffix sums, rounding up to the grid. The stored integer `delta` starts at 1 and adds upward-rounded sums of tails in grid units for each $D_l D_l$, $D_l g$ and $zg$, where $l$ runs over both Cartesian coordinates. Thus with

$$
b=\texttt{delta}\,(N+2)^2/H,\qquad \epsilon=2^{92} b,
$$

each individual tail is at most $b/(N+2)^2$, and $1/H\le b/(N+2)^2$. The program requires $\epsilon<2^{-33}$.

On the entire step, each component of $D$ differs from its constant term by at most the sum of the absolute higher coefficients. Taking the two distances of these intervals from zero, squaring, adding and taking a downward-rounded square root gives a lower bound. Let $d$ be the minimum over pairs. The code checks $d>2^{-14}$ and also checks an absolute coefficient sum below 120 for each vector.

The following conservative estimates justify the large safety factor in $\epsilon$.

* The coefficient errors and omitted terms give $|z-|D|^2|\le b$. In particular $2^{-30}<z<2^{14}$.
* For $2zg'+3z'g$, coefficient $n-1$ for $1\le n<N$ has absolute residual at most $2n z_0/H$ from rounding $g_n$. The remaining terms have coefficient factors at most $5N$ times the corresponding absolute products in the $zg$ tail. Therefore the residual of this scalar equation has absolute value at most $2^{16}b$ throughout.
* The identity $(z^{3/2}g)'=\tfrac12\sqrt z(2zg'+3z'g)$, the initial error at most $1/H$, and the displayed bounds for $z$ imply $|z^{3/2}g-1|<2^{24}b$. Multiplying by $z^{-3/2}<2^{45}$ gives $|g-z^{-3/2}|<2^{69}b$. The derivative of $s^{-3/2}$ on $s\ge2^{-30}$ is at most $2^{76}$ in magnitude. Consequently $|g-|D|^{-3}|<2^{77}b$.
* For each coordinate of a pair force the rounding residual after two differentiations is at most $2N(N+1)(N+2)/H\le 3000b$. Its omitted product tail contributes at most $b$, and replacing $g$ by the true inverse cube at $Q$ costs at most $120\cdot2^{77}b$ since $\eta<1$. Summing with partner masses totaling at most 9 and allowing a factor two for the Euclidean norm is below $2^{90}b$.

Writing $A$ for Newtonian acceleration, we have in particular, in the maximum body norm,

$$
\|Q''-\eta^2 A(Q)\|+2/H\le\epsilon .
$$

The extra $2/H$ covers the initial derivative rounding. All derivatives in this residual are with respect to normalized time.

### Transporting uncertainties

Use an enclosure of the following form at the start of each step. For some vector $\xi$ with at most 36 entries in $[-1,1]$, the exact position and velocity differ from the computed centers by

$$
U\xi+u,\quad V\xi+v,\qquad \|u\|\le e,\quad \|v\|\le f .
$$

Here $U,V$ are real matrices stored as integers at scale $H$. There is one common $\xi$ for positions and velocities. Initially $e=f=0$ and the twelve columns represent independent coordinate errors of $2^{130}/H$ in positions and velocities. This includes the prescribed exact initial data by taking $\xi=0$. Keeping columns across steps allows the calculation to track rotations and cancellations of perturbations.

For any matrix $M$ let $w(M)$ be the maximum absolute row sum. This is the matrix norm used by the routine named norm. For a matrix with six rows, $\|M\xi\|\le 2w(M)$ in maximum body norm. For a six by six matrix the induced body operator norm is at most $2w(M)$ as well.

### Enclosing the derivative of acceleration

The routine jac approximates $\mathcal J=\eta^2 DA(Q)$ by a matrix polynomial $J$ of degree less than $K=18$. Here $DA$ denotes the derivative with respect to the six positions. For a pair displacement $D$ write $Z=|D|^2$. The force derivative before multiplying by the partner mass is

$$
\eta^2 |D|^{-3}\frac{Z I-3DD^{\mathsf T}}{Z}.
$$

The polynomial arithmetic encloses each function on $[0,1]$ as a polynomial of degree less than $K$ with an absolute error. Both are stored at scale $S$. Conversion takes $K/S$ for rounding plus the absolute sum of omitted coefficients. When multiplying polynomials $a,b$ with errors $r,s$, add the coefficient tail from degree $K$, $K/S$ for rounding, and $r(\|b\|_1+s)+s\|a\|_1$ where $\|\cdot\|_1$ sums absolute coefficients. Addition and integer scaling use the triangle inequality. These rules follow by expanding the product and using $|\tau|\le1$.

The code encloses $Z$ from both components of $D$ directly. It encloses $\eta^2 |D|^{-3}$ by converting the nominal polynomial $g$, adding the $2^{77}b$ error proved above, and multiplying by $h^2/2^{80}$ with another $K/S$ rounding allowance. For each matrix entry, formal polynomial division proposes a quotient $c$. The residual of the numerator minus $cZ$ is then enclosed using the polynomial rules. Its absolute bound divided by $d^2$ bounds the quotient error. Thus no accuracy assumption on the proposed quotient is necessary.

The operator norm of a two by two matrix with entries bounded by $\lambda$ is at most $2\lambda$. A relative displacement changes by at most twice the maximum body perturbation. Summing partner masses at most 9 gives the factor 36 in the returned bound $\lambda_J=\texttt{loss}/S$ for $\|\mathcal J-J\|$. Contributions to the off-diagonal body blocks enter with a plus sign, and those to the diagonal with a minus sign.

### Linearized motion and its residual

The transport routine builds a matrix polynomial $W$ with $W_0=U$, $W_1$ equal to $\eta V$ rounded down and, for $0\le k<K$,

$$
W_{k+2}=\operatorname{floor}_H
 \left(\frac{\sum_{i=0}^k J_i W_{k-i}}{(k+1)(k+2)}\right).
$$

The matrix product of horizontally stacked Jacobian coefficients and vertically stacked perturbation coefficients in reverse order computes the convolution. The floor is entrywise to multiples of $1/H$. Define $\delta_W$ as the integer defect returned by transport divided by $H$. It bounds

$$
\|(W_1-\eta V)\xi\|+\sup_{[0,1]}\|(W''-\mathcal J W)\xi\|.
$$

Indeed, one entrywise rounding costs at most $72/H$ in body norm after multiplication by $\xi$. The first derivative rounding and all second derivative coefficient roundings together cost at most $72(K+2)^3/H$ since $1+\sum_{k=0}^{K-1}(k+1)(k+2)\le(K+2)^3$. The omitted product costs at most twice the tail using the coefficient row sums $w(J_i),w(W_j)$, by submultiplicativity. Finally the Jacobian error costs at most $2\lambda_J\sum_j w(W_j)$. These are exactly the terms used in the code.

### Existence and nonlinear error

Let $q$ denote the actual position as a function of normalized time on the step. In the tube $\|q-Q\|\le d/200$, every pair displacement on every segment from the nominal configuration to the actual one has length at least $0.99d$. The derivative of the force map has norm $2/|D|^3$. Thus the scaled acceleration is Lipschitz there with constant

$$
\ell=\frac{36\eta^2}{(0.99d)^3}=\frac{\texttt{x}}{\texttt{y}}<1 .
$$

Integrating the acceleration difference twice, up to a putative first exit, bounds the supremum of $\|q-Q\|$ by

$$
T_*=\frac{2w(U)+e+\eta(2w(V)+f)+\epsilon}{1-\ell/2}.
$$

The factor $1/2$ follows by integrating the kernel $\tau-s$ for $0\le s\le\tau\le1$. The upward-rounded value, called tube in the code, must be strictly less than $d/200$. Hence there is no first exit. Separations stay positive, acceleration is bounded, and smooth continuation gives existence through the step.

The second derivative of $D\mapsto D/|D|^3$ has norm at most $24/|D|^4$. Differentiating twice gives three terms bounded by $3/|D|^4$ each and a fourth bounded by $15/|D|^4$. Taylor's theorem therefore bounds the scaled acceleration error beyond its linearization by

$$
\frac12\cdot9\cdot24\eta^2\frac{(2T_*)^2}{(0.99d)^4}
\le 500\eta^2 T_*^2/d^4 .
$$

Set $R_*=\epsilon+\delta_W+500\eta^2 T_*^2/d^4$. For the remainder $q-Q-W\xi$, its second derivative is $\mathcal J$ applied to that remainder plus the nominal, linearized and nonlinear defects. Initial derivative rounding is already included in $R_*$. Integrating twice and then once gives the following valid bounds for the new residual position and physical velocity errors, rounding upwards throughout.

$$
e_+=\frac{e+\eta f+R_*}{1-\ell/2},\qquad
f_+=f+\frac{R_*+\ell e_+}{\eta}+\frac{74}{H}.
$$

The new nominal position and perturbation matrix are $Q(1),W(1)$. Their physical velocities $Q'(1)/\eta,W'(1)/\eta$ are floored, costing at most $2/H$ and $72/H$ respectively. This explains the final 74.

### Changing the enclosure and finishing

Every 21 steps, if 36 columns are present the oldest 12 columns are enclosed by twice their respective maximum absolute row sums and added to the residual radii. There are now at most 24 retained columns. A reduction in precision floors the centers, retained entries and radii at the new scale. In units of the new grid the cost is at most $2+48+1$ for each of position and velocity, covered by 52. Twelve new columns then encode the residual radii as coordinate boxes. This preserves the enclosure because each coordinate of a vector of body norm at most $e$ has absolute value at most $e$. The two residual radii can now be reset to zero.

At the final time all columns are enclosed by twice the respective row norms. The function verify constructs rational intervals for $X,\dot X,Y,\dot Y$ from the resulting box. It checks $R^2>64$, $0<r^2<4$, $J<-3/10$, and $X\cdot\dot X>0$ with $(X\cdot\dot X)^2>(169/25)R^2$. The exact tick check enforces $T\ge62$. Therefore the finite lemma and the escape argument apply.

This is a computer-assisted proof proposal. Review of the implementation and mathematical estimates is still needed. It has not been formalized in a proof assistant.


### Additional checks

The optional command `python3 checks.py` uses the recorded run for six deliberately corrupted terminal boxes. It also checks 100 polynomial products and tails, tests the transport recurrence and its full residual for each possible matrix width, and compares all twelve terminal intervals with the earlier C++ calculation if `../burrau/certificate.log` is present. The two implementations share the nominal recurrence and the analytic escape argument. Only the full `run.py` replay verifies the path from the initial conditions.
