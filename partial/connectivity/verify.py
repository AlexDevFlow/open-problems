"""Verify orbit sizes and labelled counts for every edge size."""
from collections import Counter
from itertools import permutations, combinations
from math import comb, factorial
from pathlib import Path
import sys
if not __debug__:
    raise RuntimeError("Enable assertions for the checker")
pairs = list(combinations(range(5), 2))
def image(edges, perm):
    return tuple(sorted(tuple(sorted((perm[i],perm[j]))) for i,j in edges))
def graph(h):
    return tuple(e for i,e in enumerate(pairs) if h>>i&1)
def nbr(t):
    return tuple(j for j in range(5) if t>>j&1)

def census(file):
    stats = Counter()
    reps = {}
    seen = set()
    for line in Path(file).read_text().splitlines():
        h,*t = map(int,line.split())
        assert len(t)==4 and 0<=h<1024 and all(0<=u<32 for u in t)
        if h not in reps:
            g=graph(h)
            names = [image(g,p) for p in permutations(range(5))]
            maps = []
            for p in permutations(range(5)):
                if image(g,p)==g:
                    maps.append([sum(1<<p[j] for j in nbr(i)) for i in range(32)])
            reps[h]=min(names),maps
        gname,maps=reps[h]
        # All listed hidden codes of any one isomorphism class must agree.
        assert not any(key!=h and reps[key][0]==gname for key in reps)
        labels=Counter(tuple(sorted(tab[u] for u in t)) for tab in maps)
        name=(gname,min(labels))
        assert name not in seen
        seen.add(name)
        aut=labels[tuple(sorted(t))]
        for k in Counter(t).values():aut*=factorial(k)
        assert 2880%aut==0
        stats[len(gname)+sum(u.bit_count() for u in t)]+=2880//aut
    # Compare independently with the labelled count at each edge size.
    for k in range(31):
        total=comb(30,k)
        assert stats[k]==total, (k,stats[k],total)
    print("Validated",len(seen),"orbits covering",sum(stats.values()),"labelled inputs.")

if __name__=="__main__":
    census(sys.argv[1])
