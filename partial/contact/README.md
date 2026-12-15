# One-dimensional contact process

For [problem 34](https://lefttosolve.com/physics/p/one-dimensional-contact-process-critical-rate) the proposed lower bound on the critical infection rate is **1.566**. Recovery has rate 1 and infection has rate $\lambda$ per occupied neighbor. The upper endpoint 1.942 is from [Liggett](https://projecteuclid.org/euclid.aop/1176988285). The catalogue's lower benchmark 1.5517 is from [Sudbury](https://www.cambridge.org/core/journals/journal-of-applied-probability/article/rigorous-lower-bounds-for-the-critical-infection-rate-in-the-diffusive-contact-process/73A264711AF03F2BC642EFC8246C8886). The exact rate remains open.

Use Python 3.12 with NumPy from `requirements.txt`. Run `python3 -I run.py` for the certificate and `python3 check.py` for a separate scalar check on every state.

## Comparison

Start a process from the full left half-line, using the same recovery marks and infection arrows as the ordinary process starting from zero. Keep the rightmost occupied position $R$ and the binary word of occupancy at $R-1,\ldots,R-K$, with $K=20$. Force all positions strictly farther left to be occupied. At a shift fill any positions falling into that forced region. This construction only adds infections to the ordinary graphical dynamics. In particular at a retreat the newly observed sites are ones because they were previously forced. Events wholly inside the forced region need no simulation. There is a bounded total rate of relevant events, so the construction is nonexplosive. Equivalently one can follow each ordinary infection path from zero and see that no step or recovery in the dominating process removes its coverage.

For a word $s$, write $s_0=s_{K+1}=1$ and let $d$ be the first index at least 1 with $s_d=1$. The relevant events are

| Event | Rate | Change in $R$ | New word |
| --- | ---: | ---: | --- |
| Infection on the right | $\lambda$ | $+1$ | prepend 1 and drop last bit |
| Recovery of the edge | 1 | $-d$ | discard first $d$ bits and pad with ones to length $K$ |
| Flip of bit $i$ | 1 if occupied, otherwise $\lambda(s_{i-1}+s_{i+1})$ | 0 | toggle that bit |

If $d=K+1$ the new word is all ones. The first state bit is the most significant bit. The retreat index in integer notation is $((s+1)2^d-1)\bmod 2^K$.

## Finite drift certificate

Set $\lambda=783/500$. For integer potential $x$ and $S=10^8$, use $F(R,s)=R+x_s/S$. Each event $e$ has rate $a_e/500$, shift $h_e$ and new state $t_e$. The program verifies

$$
500 S\,\mathcal L F(s)=\sum_e a_e(S h_e+x_{t_e}-x_s)\le -496835
$$

for every one of the $2^{20}$ states. It finds $x$ from zero by adding the floor of that sum divided by $\sum_e a_e$ in each state, then subtracting the value at the all-ones word from every entry. The 305 updates only find a candidate. The final direct evaluation has no rounding.

The compensated process $F_t-F_0-\int_0^t\mathcal L F(s_u)\,du$ is a martingale. Bounded rates and jumps give uniformly bounded second moments of its increments over unit intervals. At integer times the martingale divided by time tends to zero almost surely, by convergence of the martingale series of differences divided by their indices and Kronecker's lemma. The potential is bounded because the state set is finite. Thus at all sufficiently large integer times the right edge is strictly negative. Reflecting the comparison, a second process starting from the right half-line has a strictly positive left edge at those times. The true cluster is contained in both on the same graphical construction, so it dies almost surely. Monotonicity then gives the lower bound.

## Integer checks

The potential is checked to have magnitude at most $1000S$. There are at most 22 rates, each with numerator at most 1566. Displacements have magnitude at most 21. The weighted sums, including all intermediate partial sums, are bounded in magnitude by $22\cdot1566\cdot2021S<2^{63}$. The update divides by positive rates before subtracting the normalization constant, so it also fits. The vectorized implementation flips a bit by reversing pairs of adjacent blocks. `check.py` independently reconstructs words with strings, counts infection arrows individually and recomputes all final inequalities with arbitrary-precision integers.
