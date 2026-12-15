"""Finite rational system for the seven-qubit, rank-26 test."""
if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")

from fractions import Fraction as Q
from math import comb
from itertools import product, combinations_with_replacement
from collections import Counter
import json
from pathlib import Path
from functools import lru_cache

p=Q(26,128)
keys=sorted((a+b+r,a+c+r,b+c+r,r)
            for r in range(0,8,2) for a,b,c in combinations_with_replacement(range(8),3)
            if a+b+c+r<=7)
n=len(keys)
const=n+7
dim=const+1
def key(i,j,k,r):
    return keys.index(tuple(sorted((i,j,i+j-2*k+r)))+(r,))
def diag(i):return keys.index((0,i,i,0))
def coeff(i):return Q(comb(7,i),p)

def add(v,i,c):
    v[i]=v.get(i,0)+c
def plus(v,u,c=1):
    for i,w in u.items():add(v,i,c*w)
def clean(v):
    return {i:w for i,w in v.items() if w}
def wt(a):return a.bit_count()
@lru_cache(None)
def triple(i,j,k,cat,mode,contrast):
    # cat records membership of the distinguished qubit 0 in X and Y.
    # contrast means both X,Y contain site 1, with axis coefficients 1,-1,0.
    z={}
    for r in range(0,k+1,2):
        a=key(i,j,k,r)
        if mode=='P': count=comb(k,r)
        elif mode=='Q':
            count=-4*(comb(k,r) if cat==0 else comb(k-1,r) if cat==3 else 0)
        else: raise ValueError(mode)
        if contrast and count:
            free=k-int(mode=='Q' and cat==3)
            count*=1-Q(3*r,2*free)
        add(z,a,count)
    if mode=='Q' and i==j==k:
        add(z,diag(i),1/p)
        if cat==0:add(z,n+i,1)
    return clean(z)

def pair(a,b,mode='P',contrast=False):
    return triple(wt(a),wt(b),wt(a&b),2*(a&1)+(b&1),mode,contrast)

def basis(q,contrast,mode):
    # independent columns. No completeness of the decomposition is needed.
    out=[]
    offset=1+int(contrast)
    for bit in ([0] if mode=='Q' else [0,1]):
        for weight in range(7-offset-2*q+1):
            col={}
            for a in range(128):
                if a&1!=bit or contrast and not a&2:continue
                if wt(a)!=weight+q+bit+int(contrast):continue
                pairs=[a>>(2*j+offset)&3 for j in range(q)]
                if all(t in (1,2) for t in pairs):
                    col[a]=(-1)**pairs.count(1)
            assert col
            out.append(col)
    return out

def blocks():
    for contrast,q in [(False,0),(False,1),(False,2),(False,3),(True,0)]:
        for mode in ('P','Q'):
            B=basis(q,contrast,mode)
            A=[]
            for x in B:
                row=[]
                for y in B:
                    cnt=Counter()
                    for a,sign in x.items():
                        for b,t in y.items():
                            cnt[wt(a),wt(b),wt(a&b),2*(a&1)+(b&1)]+=sign*t
                    z={}
                    for ix,mul in cnt.items():
                        plus(z,triple(*ix,mode,contrast),mul)
                    row.append(clean(z))
                A.append(row)
            yield A

def conditions():
    eq=[{diag(0):1,const:-p**3}]
    ge=[]
    total={const:-p}
    mac={}
    shadow={}
    for k in range(8):
        i=diag(k)
        add(total,i,coeff(k))
        add(mac,i,coeff(k)*(21-4*k-int(k==1)/p))
        add(shadow,i,(-1)**k*coeff(k))
        ge.append({i:1})
    eq+=[total,mac]
    ge.append(shadow)
    for i in range(8):
        a=(1<<i)-1
        z={diag(i):-1/p}
        for b in range(128):plus(z,pair(a,b))
        eq.append(clean(z))
    for bit in (0,1):
        for k in range(7):
            a=2*((1<<k)-1)+bit
            z={diag(wt(a)):-1/p}
            plus(z,pair(a,1),-1/p)
            for b in range(0,128,2):plus(z,pair(a,b),4)
            eq.append(clean(z))
    # h0 = p^2 E[alpha], h_j is the mean E[alpha*tr(P_X^2)], 0 not in X.
    ge.extend([{n+i:1} for i in range(7)])
    cap=Q(1,5)
    u=Q(7,200)
    ge.append({diag(1):1/p**3,n:-2*u/p**2,const:u**2})
    h={n+i:-comb(6,i) for i in range(7)}
    add(h,n,1/(4*p))
    add(h,diag(1),cap/(4*p**2))
    ge.append(h)
    return eq,ge

def verify(data):
    eq,ge=conditions()
    den=data['den']
    assert isinstance(den,int) and den>0
    z={}
    for rows,vals,flag in [(eq,data['eq'],False),(ge,data['ge'],True)]:
        for v,w in zip(rows,vals,strict=True):
            assert isinstance(w,int) and (not flag or w>=0)
            plus(z,v,Q(w,den))
    for A,U in zip(blocks(),data['squares'],strict=True):
        for u in U:
            assert len(u)==len(A) and all(isinstance(t,int) for t in u)
            for i,row in enumerate(A):
                for j,v in enumerate(row):
                    plus(z,v,Q(u[i]*u[j],den**2))
    residual=sum(16*abs(z.get(i,0)) for i in range(const))
    print('constant',float(z.get(const,0)),'residual bound',float(residual))
    gap=-z.get(const,0)-residual
    if gap<=Q(99,100):raise ValueError('Insufficient separation')
    print('exact strict margin',gap)
    print('PASS. Rank 26 is excluded by the stated necessary conditions.')

if __name__=='__main__':
    verify(json.loads(Path(__file__).with_name('dual.json').read_text()))
