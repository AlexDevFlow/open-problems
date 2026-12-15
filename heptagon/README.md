# Chenciner’s question for seven Newtonian bodies

**Locally verified in Lean 4.33.1.** This note addresses [problem 17](https://lefttosolve.com/physics/p/centered-cocircular-central-configurations-seven-bodies). The accompanying formal proof covers both angles and Cartesian coordinates. The approach builds on [Zhiqiang Wang, Sections 2–4](https://arxiv.org/abs/2211.14820), in particular the comparison with cyclically permuted masses and the weighted Laplacian argument. The main additional estimates here are (3), (6) and (7) below.

**Claim.** Seven distinct points on the unit circle, with positive masses, center of mass zero and Newtonian acceleration $-\lambda q_i$ at each $q_i$, form a regular heptagon with equal masses.

## 1. Set-up

Normalize the masses to sum to one, rescaling $\lambda$ accordingly. Use cyclic order and write $q_i=(\cos\theta_i,\sin\theta_i)$ with strictly increasing lifts in a span less than $2\pi$. Set $c_{ij}=q_i\cdot q_j$, $r_{ij}=|q_i-q_j|$ and $H_{ij}=1/r_{ij}$ for $i\ne j$, with $H_{ii}=0$. Define
$$
E(m,\theta)=m^\top H m,\qquad C(m,\theta)=\sum_i m_i q_i.
$$
This energy counts each pair twice. Taking radial and tangential components of the acceleration equation and using $1-c_{ij}=r_{ij}^2/2$ gives
$$
 Hm=L\mathbf1,\qquad
 \sum_{j\ne i}m_j\frac{\sin(\theta_j-\theta_i)}{r_{ij}^3}=0,\qquad L=2\lambda=E(m,\theta). \tag{1}
$$
In particular the first variation of $E$ in the angles vanishes, and $C(m,\theta)=0$ by hypothesis.

We will compare with any other strictly ordered angles $\phi$ of span less than $2\pi$, keeping the same masses in order. The estimate needed is
$$
 E(m,\phi)-L\ \ge\ b |C(m,\phi)|^2,\qquad
 b=\begin{cases}1/8& L<5/8,\\ 1/6& L\ge5/8.\end{cases} \tag{2}
$$
The inequality will be strict whenever the angle changes are nonconstant.

## 2. A second moment estimate at equilibrium

Fix an arbitrary reference axis for the angles and put $s=\sum_i m_i\cos(2\theta_i)$. In this section $\mathbb E$ averages over two independently sampled indices of law $m$, including equal indices unless excluded, and $a=\cos(\theta_i+\theta_j)$. Centering gives $\mathbb E a=0$. The identity $c_{ij}a=(\cos 2\theta_i+\cos 2\theta_j)/2$ gives
$$
 \mathbb E[c_{ij}a]=s,\qquad \mathbb E[H_{ij}c_{ij}a]=Ls .
$$
Multiply the tangential equation in (1) by $m_i\sin(2\theta_i)$ and sum over $i$. Averaging with the swapped sum gives
$$
 0=-\sum_{i\ne j}m_i m_j \frac{\sin^2(\theta_j-\theta_i)}{r_{ij}^3}a
   =-\tfrac12\mathbb E[H_{ij}(1+c_{ij})a].
$$
Consequently $\mathbb E[r_{ij}a]=2\mathbb E[H_{ij}(1-c_{ij})a]=-4Ls$, including zero on the diagonal. Subtract the affine approximation $1-c_{ij}+1/4$ to the distance. For $0\le r\le2$ we have $|r-r^2/2-1/4|\le1/4$. Thus
$$
 |(4L-1)s|=\left|\mathbb E[(r_{ij}-(1-c_{ij})-1/4)a]\right|\le1/4 .
$$
If $L\ge5/8$ then $|s|\le1/6$. Varying the reference axis proves
$$
 \sum_i m_i (u\cdot q_i)^2\le\beta:=7/12
 \quad\text{for every unit vector }u. \tag{3}
$$

## 3. Energy cost of moving the angles

Rotate the target angles by a common constant so that $d_i=\phi_i-\theta_i$ have $\sum_i m_i d_i=0$. Write $V=\sum_i m_i d_i^2=\frac12\sum_{i,j}m_i m_j(d_i-d_j)^2$. For $0<t<2\pi$ let $h(t)=1/(2\sin(t/2))$. For any $t,w$ in that interval,
$$
 h(w)-h(t)-h'(t)(w-t)\ \ge\ \tfrac12 B(t)(w-t)^2,\quad
 B(t)=\frac{\sin z}{8z\cos^2 z},\quad z=\frac{|t-\pi|}{2}. \tag{4}
$$
At zero use the continuous value. To see this, $h(t)$ is a convex function of $(t-\pi)^2$. Indeed its derivative in this variable is $B(t)/2$. The expression $8B(t)=(\tan z/z)\sec z$ is increasing in $z$ by convexity of tangent on $[0,\pi/2)$. The tangent inequality in the squared variable gives (4).

We use a polynomial lower estimate with $v=\sin^2 z=(1+\cos t)/2$,
$$
 B(t)\ \ge\ \tfrac18(1-v)^{-5/6}
 \ \ge\ \tfrac18(1+\tfrac56v+\tfrac{55}{72}v^2). \tag{5}
$$
For the first inequality, $\sin z/z\ge(\cos z)^{1/3}$. The derivative of the logarithm of their ratio has numerator $z(1+2\cos^2 z)-3\sin z\cos z$ over $3z\sin z\cos z$. This numerator vanishes at zero and has derivative $4\sin z(\sin z-z\cos z)\ge0$. The second inequality follows by Taylor's formula with nonnegative third derivative.

Apply (4) to the positive differences for each $i<j$. The linear terms cancel by (1). When $V>0$ define a probability on these pairs by
$$
 p_{ij}=m_i m_j(d_i-d_j)^2/V .
$$
We obtain $E(m,\phi)-L\ge V\sum_{i<j}p_{ij}B(\theta_j-\theta_i)\ge V/8$. When $L\ge5/8$, centering and (3) give
$$
 \sum_{i<j}p_{ij}c_{ij}=-\frac{|\sum_i m_i d_i q_i|^2}{V}\ \ge\ -\beta .
$$
The equality follows by expanding the square, and the bound follows by Cauchy–Schwarz in the direction of the vector sum. Hence the mean of $v$ is at least $(1-\beta)/2=5/24$. Jensen's inequality for the increasing convex polynomial in (5) now yields
$$
 E(m,\phi)-L\ \ge\ \frac{50047}{331776}V\qquad (L\ge5/8). \tag{6}
$$

## 4. Controlling the displaced centroid

For $V>0$, centering and the strict chord versus arc inequality give
$|C(m,\phi)|\le\sum_i m_i |q(\phi_i)-q(\theta_i)|<\sum_i m_i|d_i|\le\sqrt V$,
where $q(t)=(\cos t,\sin t)$. This proves (2) when $L<5/8$.

For $L\ge5/8$ choose the reference axis so the sine component of the new centroid is its full length. For any angle $\theta$ and nonzero $d$, put $t=d/2$. Then
$$
 \left(\frac{\sin(\theta+d)-\sin\theta}{d}\right)^2
 =\left(\frac{\sin t}{t}\right)^2(\cos\theta\cos t-\sin\theta\sin t)^2
 \le \cos^2\theta+\tfrac34\sin^2\theta .
$$
Indeed weighted Cauchy–Schwarz introduces the factor $\cos^2t+\tfrac43\sin^2t=1+\sin^2t/3$. It is canceled by $(\sin t/t)^2\le 1/(1+\sin^2t/3)$. For the latter, set $x=|\sin t|$. We have
$|t|\ge\arcsin x\ge x/\sqrt{1-x^2/3}$,
where the last inequality follows by comparing derivatives using $(1-x^2/3)^3\ge 1-x^2$ and continuity at one. Use the limiting quotient at $d=0$.

Subtracting the initial sine component, which is zero, and applying weighted Cauchy–Schwarz across indices gives
$$
 |C(m,\phi)|^2\le V\sum_i m_i(\cos^2\theta_i+\tfrac34\sin^2\theta_i)
 \le \tfrac{43}{48}V . \tag{7}
$$
Now $50047/331776-(43/48)/6=511/331776>0$. This proves (2) with strictness for $V>0$. When $V=0$ the two configurations differ by a rotation and equality holds.

## 5. Mass comparison and the regular heptagon

For angles $\psi$ let $A_b(\psi)=H(\psi)-b(\cos(\psi_i-\psi_j))_{ij}$, including diagonal entries $-b$. At any centered configuration with constant radial sum $L$ one has $A_bm=L\mathbf1$. For any probability vector $p$ set $x_i=(p_i-m_i)/m_i$. Expansion gives
$$
 p^\top A_b p-L
 =-\sum_{i<j}m_i m_j\big((A_b)_{ij}-L\big)(x_i-x_j)^2. \tag{8}
$$
Indeed $A_b-L\mathbf1\mathbf1^\top$ kills $m$, so scaling both sides of this matrix by the diagonal mass matrix gives zero row sums. If every off-diagonal entry of $A_b$ exceeds $L$, (8) is strictly negative unless $p=m$.

Each off-diagonal entry equals $1/r+br^2/2-b$ for $0<r\le2$. At $b=1/8$ the minimum is $5/8$ at $r=2$. At $b=1/6$ the minimum is attained at $r=\sqrt[3]{6}$ and equals
$$
 D=\tfrac32\,6^{-1/3}-\tfrac16>0.6586 . \tag{9}
$$
The last comparison follows by cubing positive rationals.

Let $\omega$ be the regularly spaced angles, $u_i=1/7$ and $L_*=E(u,\omega)$. This configuration is centered and has constant radial sum. The three distinct chord lengths $r_j=2\sin(j\pi/7)$ for $j=1,2,3$ have squares equal to the three roots of $X^3-7X^2+14X-7$. Indeed, for a nontrivial seventh root $\zeta$, the geometric sum divided by $\zeta^3$ gives $y^3+y^2-2y-1=0$ with $y=\zeta+\zeta^{-1}=2-X$. Substitution and sign tests in the chord variable give one positive length in each interval
$$
 (0.86776,1),\qquad (1.56366,1.7),\qquad (1.94985,2).
$$
There can be only three positive roots. The rational left endpoints give
$$
 L_*=\tfrac27\sum_{j=1}^3 1/r_j
 <\frac{806585435000}{1224868329111}<0.6586<D . \tag{10}
$$

If $L\ge5/8$, apply (2) with target $\omega$. Use (8) at $(u,\omega)$ with $p=m$ and $b=1/6$. By (9)–(10),
$$
 L\le E(m,\omega)-\tfrac16|C(m,\omega)|^2
   =m^\top A_{1/6}(\omega)m\le L_*<D .
$$
Consequently in both cases of (2) every off-diagonal entry of $A_b(\theta)$ strictly exceeds $L$.

Finally take $\phi=(\theta_2,\ldots,\theta_7,\theta_1+2\pi)$. Reassigning the masses to the original angles puts $p=(m_7,m_1,\ldots,m_6)$ there. By (2) and (8),
$$
 L\le E(m,\phi)-b|C(m,\phi)|^2
 =p^\top A_b(\theta)p\le L .
$$
Equality in (8) forces $p=m$, so all masses coincide. Equality in (2) forces all seven successive angular gaps to be equal, hence each is $2\pi/7$. Conversely the equal-mass regular heptagon is centered and satisfies (1) by symmetry. This concludes the argument.

## Verification scope

Run **python3 check.py** in this directory to reproduce [the exact arithmetic audit](audit.txt) of (6), (7), (9) and (10). The checker uses rational arithmetic and checks the signs at all six interval endpoints. Run **./check.sh** for the full Lean proof and kernel replay. The formal proof uses slightly different scalar estimates, detailed in [the verification guide](VERIFY.md). This is a local check of our own formal statement. No historical priority or external acceptance is claimed.
