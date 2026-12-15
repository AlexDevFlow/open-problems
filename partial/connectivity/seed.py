from collections import Counter
import math
def enumer(n,edges,ports):
    a,b,c,d=ports
    cnt=Counter()
    for mask in range(1<<len(edges)):
        p=list(range(n))
        for i,(l,r) in enumerate(edges):
            if mask>>i&1:
                x,y=p[l],p[r]
                if x!=y:p=[x if j==y else j for j in p]
        x,y=p[a]==p[b],p[c]==p[d]
        j=not x and not y and {p[a],p[b]}=={p[c],p[d]}
        cnt[mask,len(set(p)),(4 if j else int(x)+2*int(y))]+=1
    return cnt
def values(cnt,q,z):
    vals=[0]*5
    for (m,k,i),mult in cnt.items():
        vals[i]+=q**(k-1)*math.prod(v for j,v in enumerate(z) if m>>j&1)*mult
    return vals
