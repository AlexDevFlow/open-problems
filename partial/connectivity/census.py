from itertools import permutations,combinations,combinations_with_replacement
from collections import Counter
import math
# hidden subgraphs up to permutation, then neighbourhood multisets.
def remap(p,edges):
    return [edges.index(tuple(sorted((p[i],p[j])))) for i,j in edges]
def bits(x,p):
    return sum(1<<j for i,j in enumerate(p) if x>>i&1)
def census(d):
    edge=list(combinations(range(d),2))
    nbr=list(combinations_with_replacement(range(0,1<<d),4))
    perms=[]
    for p in permutations(range(d)):
        perms.append(([bits(i,p) for i in range(1<<d)],remap(p,edge)))
    hist=Counter()
    cnt=0
    with open(f'term{d+4}.txt','w') as f:
        for i in range(1<<len(edge)):
            if any(bits(i,p)<i for a,p in perms):continue
            group=[a for a,p in perms if bits(i,p)==i]
            for t in nbr:
                if any(tuple(sorted(a[x] for x in t))<t for a in group[1:]):continue
                hist[i.bit_count()+sum(x.bit_count() for x in t)]+=1
                print(i,*t,file=f)
    print(sum(hist.values()),sorted(hist.items()),sum((1<<k)*v for k,v in hist.items()))
census(5)
