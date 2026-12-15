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

The [recorded run](certificate.log) reached $T=17044681878009/274877906944$ (about 62.00819) in 2,554 accepted steps. Re-evaluating the terminal box by rational interval operations gives these outward-rounded values.

| Quantity | Lower | Upper |
| --- | ---: | ---: |
| $R^2$ | 77.85378525 | 77.85378526 |
| $r^2$ | 1.14438372 | 1.14438373 |
| $X\cdot\dot X$ | 24.02134102 | 24.02134103 |
| $J$ | −0.33572123 | −0.33572122 |

Here $\dot R=X\cdot\dot X/R$. [endpoint.py](endpoint.py) checks the finite inequalities using the full dyadic box. It also checks that the box is consistent with the conserved energy, total momentum, angular momentum and center of mass. These consistency tests alone cannot establish the orbit. Early diagnostics in the log display some extremely small errors as zero because the display uses floating point. The integer radii used in the proof are strictly positive.

Sections below give the validation algorithm for this lemma. First we prove why these particular inequalities suffice.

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

[validate.cpp](validate.cpp) works in the original coordinates and physical time, including through close encounters. It uses short steps, high-order polynomials, and a bound on the differential equation residual on each whole step. No convergence assumption about an infinite Taylor expansion is required.

The spatial scale is $H=2^P$. Integers for positions, velocities, polynomial coefficients, and errors represent their value divided by $H$. Step length is $\eta=h/2^{40}$ with integer $0<h<2^{40}$. A floating estimate only proposes $h$ and prints diagnostics. Every acceptance test uses integers. GMP integers hold all large quantities. Time ticks use a signed 64-bit long and the loop terminates before $63\cdot2^{40}$ ticks. Polynomial order $N\le1500$ keeps all small index products within signed 32-bit range.

In this description $E,F$ denote the **physical** position and velocity error radii (the stored integers divided by $H$). Each is a maximum over bodies of the Euclidean norm in the plane. Initially the centers are the prescribed data exactly and both radii are $2^{200}/2^{1472}$. When lowering $P$, `trim` shifts centers down and allows four new units on both radii. One unit covers rounding the old radius down and two cover the Euclidean rounding of two coordinates.

### Polynomial construction

Use normalized time $\tau\in[0,1]$. Each position polynomial $Q_i$ has degree $N+1$, starts at its stored center and has first coefficient $\eta$ times its velocity center rounded down coordinatewise. For the cyclic pairs $(1,2),(2,3),(3,1)$ put $D=Q_k-Q_j$. For each pair maintain polynomials $z,g$ of degree $N-1$ representing squared separation and inverse cubed separation. Subscripts below denote coefficients in increasing powers of $\tau$.

1. For $0\le n<N$ take $z_n$ equal to the coefficient of $D\cdot D$ rounded down to the grid. The convolution doubles the off-diagonal terms and includes the middle square once.
2. Set $g_0$ to $z_0^{-3/2}$ rounded down (integer square root after division). For $1\le n<N$ compute, rounding toward zero,

$$
 g_n=-\frac{\sum_{i=1}^n (2n+i)z_i g_{n-i}}{2n z_0}.
$$

This is the coefficient recurrence of $2zg'+3z'g=0$.

3. Take the coefficient of degree $n$ in $\eta^2 D g$, divide by $(n+1)(n+2)$ and round on the grid. The implementation floors before the small integer division and truncates the latter toward zero, so the error is at most $2/H$ per coordinate. Add the result multiplied by $m_k$ to $(Q_j)_{n+2}$ and subtract it multiplied by $m_j$ from $(Q_k)_{n+2}$.

The code stops adding terms when several coefficients are small. This is solely an order selection heuristic. The next bounds verify the resulting finite polynomials.

### Bounding the full residual

For polynomials $A,B$ let the tail be $\sum_{i+j\ge N}|A_i||B_j|$. The routine `tail` bounds it using descending suffix sums, rounding up to the grid. The stored integer `delta` starts at 1 and adds all the tails in grid units for each $D_l D_l$, $D_l g$ and $zg$, where $l$ runs over both Cartesian coordinates. Thus with

$$
b=\texttt{delta}\,(N+2)^2/H,\qquad \epsilon=2^{105} b,
$$

each individual tail is at most $b/(N+2)^2$, and $1/H\le b/(N+2)^2$. The program requires $\epsilon<2^{-35}$.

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

### Error propagation and existence

Within position error $d/200$ of the reference trajectory, every pair separation along the line segment to the reference configuration is at least $0.99d$. For a position perturbation of norm $e$ the change in any pair displacement is at most $2e$. Combining the derivative norm of the force map with the partner mass sum gives a Lipschitz bound $L=36/(0.99d)^3$. The code forms the rational

$$
\ell=\eta^2 L=\texttt{num}/\texttt{den}
$$

and checks $\ell<1$. It rounds the following new radii upwards on the grid, with the indicated subexpressions also rounded upwards,

$$
E_+=\frac{E+\eta F+\epsilon}{1-\ell/2},\qquad
F_+=F+\frac{\epsilon+\ell E_+}{\eta}+\frac2H .
$$

Indeed, until a first exit from the tube, integration twice gives the position error supremum $e\le E+\eta F+\epsilon+\ell e/2$. The check $200E_+<d$ prevents any such exit. Positive separations and bounded velocities give existence through the whole step. Integration once bounds the derivative error and division by $\eta$ returns to physical velocity. The final $2/H$ covers the rounding of $Q'(1)/\eta$ in two coordinates. The position at 1 is the exact sum of the coefficients. This proves the enclosure inductively over all accepted steps, starting from the exact initial data.

### Terminal inequalities and reproduction

The terminal test uses the vectors $9X,9\dot X,Y,\dot Y$. Their component errors in integer units are at most $18E_{\rm int},18F_{\rm int},2E_{\rm int},2F_{\rm int}$ respectively. Absolute values plus or minus the errors bound squared lengths after clipping negative lower bounds to zero. For products the absolute error is at most $|a|\delta b+|b|\delta a+\delta a\delta b$. The code checks positivity of the radial numerator before squaring it. The resulting four comparisons are the finite lemma.

Run `python3 run.py` in this directory on a machine with a C++17 compiler, a 64-bit long and the GMP C++ development libraries installed. The wrapper compiles in a temporary directory, reruns the integration and checks the resulting endpoint with Python rational intervals. To check just the saved endpoint, run `python3 endpoint.py certificate.log`. This last test by itself does not validate the path to the endpoint.

The proof depends on the integer computation and its mathematical error analysis. It has not been formalized in a proof assistant or independently reviewed. The C++ dependency also differs from the Python-only environment used by the problem site.
