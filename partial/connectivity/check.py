"""Cross-check two-network gluing by enumerating the original edge subsets."""
from fractions import Fraction as F
from random import Random
from itertools import combinations
from seed import enumer, values

rng=Random(1534)
def calc(e,ports,n,q,w):
    N,P,Q,L,J=values(enumer(n,e,ports),q,w)
    Z=N+P+Q+L+J
    return (P+L)/Z,(Q+L)/Z,J/Z,(L*(N+J)-P*Q)/Z**2

def run(A,B):
    # external pairs 01 and 45, common pair 23, internal vertices 6 and 7
    # An exterior pair may include one of the shared vertices.
    nonzero=0
    for t in range(60):
        q=F(rng.randrange(1,20),20);u=1-q
        es=[];ws=[];laws=[]
        for i,k in enumerate([A,B]):
            pool=list(combinations(sorted(set(k+(6+i,))),2)) if len(set(k))<4 else list(combinations(k+(6+i,),2))
            if i:pool.remove((2,3))
            e=rng.sample(pool,rng.randrange(4,min(7,len(pool))+1))
            z=[F(rng.randrange(1,18),rng.randrange(1,12)) for _ in e]
            es.extend(e);ws.extend(z)
            laws.append(calc(e,k,8,q,z))
        (a,p,j,c),(b,s,k,h)=laws
        d=j-u*c;f=k-u*h
        z=1-u*p*s
        X,Y,J,C=calc(es,A[:2]+B[:2],8,q,ws)
        assert X==a+s*d/z and Y==b+p*f/z
        assert J==j*k/z
        assert C==(c*k+h*j-u*c*h-p*s*j*k)/z**2
        assert J-u*C==d*f/z**2
        assert abs(J-u*C)<=(1-u*max(X,Y))*J
        if len(set(A))<4:
            assert 0<=d<=(1-u*max(a,p))*j
            assert C*z**2 >= h*d + p*(1-s)*j*k
        nonzero+=J>0
    print(A,B,'60 exact rational direct gluing checks, positive crossing mass in',nonzero)
if __name__=='__main__':
    run((0,1,2,3),(4,5,2,3))
    run((0,2,2,3),(4,5,2,3))
    run((0,2,2,3),(4,3,2,3))
    run((0,2,2,3),(4,2,2,3))
