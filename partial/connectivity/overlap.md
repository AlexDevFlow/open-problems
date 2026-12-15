# Joining along a pair when a piece has only three distinct marks

This extension of the [composition theorem](chains.md) uses the adjacent-edge inequality and the unwired-target comparison from [Self-dual random-cluster interfaces below one, site pressure section](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/Self-dual-random-cluster-interfaces-below-one-September-23-2026/build/sections/01-pressure.tex). Neither of these two facts needs planarity. The three-point lower bound is also used in [these earlier notes on attachments](https://gist.github.com/Magicalliuning/c77dc85412d5c822276663fd6b92236f).

**Claim.** In a chain, allow any piece of arbitrary size whose two boundary pairs share a vertex. Keep the nine-vertex bound on pieces with four distinct marks, or verify (1) separately for each such piece. The end tests still satisfy (1). Each new piece intersects the previous union precisely in the two vertices of the joining pair, with disjoint edge sets. A vertex can persist across several consecutive boundaries.

## Three distinct marks

Take tests $X=I_{ov}$ and $P=I_{ow}$ with probabilities $a,p$. The crossing event $M$ now means that $v,w$ are connected while $o$ is separate. Its probability is $j$. For $u=1-q$ we have
$$
 0\le d=j-u\operatorname{Cov}(X,P)\le(1-u\max(a,p))j.
$$

For the right inequality let $H$ be the event that $w$ is connected to at least one of $o,v$. Identifying $o,v$ preserves the indicator of $H$ on each original configuration and multiplies weights by $(1-u X)/q$. By the unwired-target comparison this identification cannot increase the mean of $H$. Thus $\operatorname{Cov}(X,I_H)\ge0$. Since $I_H=P+I_M$ and $XI_M=0$, this gives $\operatorname{Cov}(X,P)\ge a j$. Interchanging $v,w$ gives the other bound.

For the left inequality, add a test edge $ow$ of activity $t$. At $t=0$ the derivative of the log partition function with respect to $t$ is $q^{-1}-(q^{-1}-1)p$, by separating the two possibilities for its endpoints. At positive activities the mixed derivative for two distinct edges equals their opening covariance divided by the product of their activities. For $ow$ and an auxiliary edge $ov$ this is nonpositive by the adjacent-edge comparison. Continuity at $t=0$ thus shows that $p$ is nondecreasing in the auxiliary activity. Parallel auxiliary edges are allowed. Hence identifying $o,v$ cannot decrease the probability of $ow$ connectivity, as the auxiliary activity tends to infinity. The new probability equals
$$
 \frac{p+j-u\mathbb E[XP]}{1-ua}=p+\frac{d}{1-ua}.
$$
This gives $d\ge0$.

## Extension and a restriction on counterexamples

Read a crossing as both pairs being disconnected and spanning the same two components. With overlapping pairs this agrees with the event above. The composition identities in (2) still hold. Indeed a disconnected exterior pair can be joined from outside precisely when its two components contain different interface vertices and the other piece joins those vertices. A crossing of the two exterior pairs requires each of the two resulting components to meet both pieces. They must use different interface vertices, which gives a crossing within each piece. Conversely two such local crossings yield an exterior crossing. These arguments include the case when an exterior mark itself belongs to the interface. All remaining algebra of (2) and the closure argument are unchanged.

There is also a consequence requiring only the ordinary covariance sign on the other piece. Let the first piece have three distinct marks. In the notation of (2),
$$
 z^2 C=h d+k(c-psj)\ \ge\ h d + p(1-s)jk .
$$
Thus $h\ge0$ suffices for $C\ge0$, with no bound on the size of either piece. In particular a smallest counterexample cannot split this way with a proper smaller second piece. One may attach any number of such three-mark pieces to either end of a single network whose two tests have nonnegative covariance.

This conclusion concerns only the specified end pairs. A general graph may have no separator of size two, or the prescribed tests may not lie on the appropriate sides of one.
