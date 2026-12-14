"""Independent finite graph and arithmetic checks. Run after independent.cpp."""
import json
from decimal import Decimal as D, getcontext
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import numpy as np
from certificate.run import apply, unpack, BASE


def require(cond):
    if not cond:
        raise ArithmeticError("cross-check failed")


def matchings(rows, cols, torus):
    # Deletion recursion on vertices, with no transfer matrices.
    adj = [0]*(rows*cols)
    for i in range(rows):
        for j in range(cols):
            here = i*cols+j
            for di,dj in [(0,1),(1,0)]:
                if di and (i+j)%2:
                    continue
                if not torus and (i+di==rows or j+dj==cols):
                    continue
                there = ((i+di)%rows)*cols+(j+dj)%cols
                adj[here] |= 1<<there
                adj[there] |= 1<<here

    @lru_cache(None)
    def count(s):
        if not s:
            return 1
        i = (s & -s).bit_length()-1
        rest = s ^ (1<<i)
        ans = count(rest)
        neighbors = adj[i] & rest
        while neighbors:
            bit = neighbors & -neighbors
            ans += count(rest ^ bit)
            neighbors ^= bit
        return ans
    return count((1<<(rows*cols))-1)


def matrix(m):
    # Build the whole one-column transfer directly from its combinatorial rule.
    n=4**m
    out=np.zeros((n,n),dtype=object)
    for incoming in range(n):
        for outgoing in range(n):
            if incoming & outgoing:
                continue
            choices=1
            for j in range(m):
                if not (incoming|outgoing) & (3 << (2*j)):
                    choices*=2
            idx = (outgoing*2)%n + (outgoing>>(2*m-1))
            out[idx,incoming]=choices
    return out


def checks():
    for r,c,z in [(1,2,2),(2,3,18),(2,5,148),(4,4,2679)]:
        require(matchings(r,c,False)==z)
    print("PASS four free-boundary reference counts")
    for m in (2,3,4):
        t=matrix(m)
        # Verify each basis vector separately, including the high limb.
        for j in range(4**m):
            v=np.zeros((3,4**m),dtype=np.uint64)
            v[:,j]=BASE-1
            y=apply(v,m)
            require(all(unpack(y,i)==t[i,j]*(BASE**3-1) for i in range(4**m)))
        print("PASS full column matrix for height",2*m)
        if m<=3:
            direct=matchings(2*m,2*m,True)
            require(direct==np.trace(np.linalg.matrix_power(t,2*m)))
            print("PASS periodic square",2*m,direct)

    # Independently evaluate logarithms. Decimal.ln is correctly rounded
    # to nearest at this precision. Enlarge by far more than one ulp.
    getcontext().prec=72
    rad={}
    for line in Path('independent.txt').read_text().splitlines():
        m,l,u=map(int,line.split())
        require(1 < l < u < 2**128)
        rad[m]=[(D(a).ln()-96*D(2).ln()) for a in (l,u)]
    lower=(rad[12][0]-rad[11][1])/2-D('1e-60')
    upper=rad[12][1]/24+D('1e-60')
    bounds=json.loads(Path('certificate/claim.json').read_text())['interval']
    print("Independent lower",lower)
    print("Independent upper",upper)
    require(D(bounds[0])<=lower<upper<=D(bounds[1]))
    a,b=map(Fraction,bounds)
    require(round(a,20)==round(b,20))
    print("PASS second enclosure lies in claim and confirms 20 places")
    print("Narrowing factor floor:",Fraction('0.00000000312')//(b-a))


if __name__=='__main__':
    checks()
