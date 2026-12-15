# Binding two electrons at nuclear charge 0.91102823

For the [fixed-nucleus problem](https://lefttosolve.com/physics/p/two-electron-atom-critical-nuclear-charge) in atomic units I obtain

$$
1/2\le Z_c \le 0.91102823 .
$$

The upper endpoint is a one-sided variational certificate. The lower endpoint follows from [Lieb's ionization theorem](https://doi.org/10.1103/PhysRevA.29.3018), which requires $N<2Z+1$ for binding. The exact charge remains open. The [high-precision estimate of Estienne et al.](https://pubmed.ncbi.nlm.nih.gov/24836241/) is a useful comparison and plays no role in the calculation. The numerical proximity to that estimate does not certify any matching lower digits.

## Reproduction

Run `python3 -I run.py` for the certificate and `python3 check.py` for a separate implementation using the Laplacian. Both need only the Python standard library. The list of 1,904 integer tuples embedded in `run.py` completely specifies the trial function. Floating-point diagonalization was used to find the list. Only integer operations are used to verify it.

## Trial function

Write $r=|\mathbf r_1|$, $s=|\mathbf r_2|$ and $t=|\mathbf r_1-\mathbf r_2|$. Put

$$
x=(s+t-r)/2,\quad y=(r+t-s)/2,\quad z=(r+s-t)/2.
$$

These variables range independently over the nonnegative octant. The distances are $r=y+z$, $s=x+z$, $t=x+y$. Integration of rotationally invariant functions uses the measure $16\pi^2rst\,dx\,dy\,dz$, obtained by integrating the overall orientation, changing the relative polar angle to $t$, and taking the Jacobian 2.

Set $U=1000$. Each tuple $(i,j,k,p)$ contributes $p(f_{ijk}+f_{jik})$ to $\psi$, where

$$
 f_{ijk}=\exp(-(ix+jy+kz)/U)=\exp(-\alpha r-\beta s-\gamma t),
 \qquad (\alpha,\beta,\gamma)=(j+k-i,i+k-j,i+j-k)/(2U).
$$

All three octant rates are positive. Each term and its weak first derivatives decay exponentially, since $x+y+z=(r+s+t)/2$ and distance gradients are bounded almost everywhere. Thus the trial is in the form domain. Exchange symmetry permits a spin singlet.

## Quadratic form

Take $D=10^8$, $Q=91102823$ and $Z=Q/D$. For a pair of terms put $(a,b,c)=D(\alpha,\beta,\gamma)$ for the first and $(d,e,f)$ for the second. Strip off the common exponential and the angular constant. Multiplication by $2D^2$ turns the integrand of the form of $H_Z+Z^2/2$ into

$$
(a d+b e+2c f+Q^2)rst
+(a f+c d)\frac{s(r^2+t^2-s^2)}2
+(b f+c e)\frac{r(s^2+t^2-r^2)}2
+2D[D rs-Q(st+rt)] .
$$

Indeed the two kinetic terms are half the dot products of the particle gradients. The mixed products of distance gradients are the two cosines given by the law of cosines. The last bracket comes from the three Coulomb terms.

For the summed rates $u=i+i'$, $v=j+j'$, $w=k+k'$, set $h=uvw$ and $(X,Y,W)=(vw,uw,uv)$. Factoring $U^3/h$ out of the exponential integral leaves independent exponentials with means $(U/h)(X,Y,W)$. The moment of degree $m$ in one coordinate is $m!$ times its mean to that power. Extract $(U/h)^3$ for the cubic terms, leaving an extra $h/U$ on the quadratics. This gives the common multiplier $U^6/h^4$.

For example, after removing those factors, the moment of $rst$ is $2[(X+Y+W)(XY+YW+WX)-2XYW]$. The first angle term uses $(y^2+xy+yz-xz)(x+z)$ before evaluating moments. The second interchanges $x,y$. The corresponding integer expressions appear in `pair`.

## Exact sign and error

The exchange symmetry supplies a common factor two by using only one ordering of the first factor and both orderings of the second. Symmetry of the form also allows doubling the off-diagonal entries. For each contribution the checker includes the signed coefficient product **before** rounding the energy upward and the squared norm downward. Every denominator is positive and all integers have arbitrary precision. No cancellation estimate is necessary. With common positive factors removed the resulting sums are

```text
upper bound on shifted numerator    -2177359269224451754748509028796
lower bound on norm numerator        130595557572827148979114
```

Hence the trial has positive norm and strictly negative shifted form. By the variational principle the spectral infimum is below the specified one-electron threshold $-Z^2/2$ at this rational charge.

## Second evaluation

`check.py` differentiates the second factor twice. For example its first-particle Laplacian divided by that factor is $\alpha^2+\gamma^2+2\alpha\gamma\cos\theta_1-2\alpha/r-2\gamma/t$. The other particle exchanges $r,s$ and $\alpha,\beta$. These identities hold weakly since the fluxes across vanishing spheres around the coincidences tend to zero. The program expands the distance polynomials by multiplication, evaluates factorial moments, and sums all ordered pairs with upward rounding. It imports the trial data and scales from the certificate.
