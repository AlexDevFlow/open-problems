# Two bounds that persist along a chain of graphs

**Partial result for [problem 15](https://lefttosolve.com/physics/p/random-cluster-connectivity-positive-correlation).** For every $0<q<1$ and arbitrary positive activities, the two end connections are nonnegatively correlated on a chain of any length made of networks of at most nine vertices each. Consecutive pieces share one pair of vertices, with no other identifications. The two vertices shared with the left piece are distinct from the two shared with the right piece. The tested connections are the two free end pairs. A piece can be nonplanar. The size of the union is unbounded. The [overlap extension](overlap.md) allows pieces of unrestricted size whenever their boundary pairs share one vertex. This does not cover arbitrary networks or arbitrary placements of probes in a chain.

## The stronger condition

A network has four distinct marked vertices arranged into two pairs. Let $a,p$ be their connection probabilities, $c$ the covariance of their connection indicators, and $j$ the total probability of the two exact crossed partitions. For these partitions both tests fail and each vertex of the first pair is connected to a different vertex of the second pair. Put $u=1-q$ and $d=j-uc$. We check
$$
 |d|\le(1-u\max(a,p))j. \tag{1}
$$
This packages the lower bound $c\ge \max(a,p)j$ together with the upper bound $uc\le (2-u\max(a,p))j$. The lower bound in particular implies the desired sign. The [nine-vertex calculation](finite.md) checks both. The lower bound and related gluing criteria have been studied in [Magicalliuning's notes](https://gist.github.com/Magicalliuning/c77dc85412d5c822276663fd6b92236f). We make no priority claim.

## Composition

Join two networks at precisely their second pair, identifying corresponding vertices. Use disjoint edge sets and multiply activities in the usual edge-subset weight. Parallel edges may be retained. Write the two sets of parameters as $(a,p,c,j,d)$ and $(b,s,h,k,f)$ with $f=k-uh$. The first pairs become the new end pairs. Then with $z=1-u p s>0$ the new quantities satisfy
$$
 A=a+s d/z,\quad B=b+p f/z,\qquad J=jk/z,\quad J-u C=df/z^2. \tag{2}
$$

To see this, take the two independent configurations before gluing. Write $X,Y$ for the exterior indicators, $P,S$ for the indicators at the shared pair and $M,N$ for indicators of exact crossings in their respective pieces. Usually identifying the two vertices reduces the sum of component counts by two. When $PS=1$ the reduction is one. Thus the independent law is tilted by $(1-uPS)/z$. The new exterior indicators are $X+MS$ and $Y+NP$. The additions have disjoint support from their original indicators, and they cannot occur simultaneously. A crossing of the new exterior pairs occurs exactly when both original pairs of tests cross. This proves the first three identities. For the last, the unnormalized joint probability is
$$
 ab-u(ap+c)(bs+h)+j(bs+h)+k(ap+c).
$$
Dividing by $z$ and subtracting $AB$ gives
$$
 C=(ck+hj-uch-psjk)/z^2,
$$
which implies the last identity of (2).

If either crossing probability is zero, (1) forces the corresponding $d$ or $f$ to vanish and (2) proves (1) for the union. Otherwise put $r=|d|/j$. Then $d\le rj\le r(1-p)$ because a crossing requires the shared test to fail. Hence
$$
 \frac{|J-uC|}{J}
 \le r\frac{1-us}{z}
 =r-\frac{us r(1-p)}{z}
 \le 1-ua-\frac{us d}{z}=1-uA .
$$
Exchanging the networks gives the other bound $1-uB$. This proves closure and induction on chain length. Merging parallel edges keeps the same connectivity law with effective activity $(1+v)(1+w)-1$.

## Reproduction

[check.py](check.py) uses [direct subset enumeration](seed.py) and exact fractions for 240 unions at rational weights. These include 180 cases where at least one piece has overlapping boundary pairs. The checks compare both means, the crossing probability and the covariance against (2). They supplement the algebraic proof of closure.
