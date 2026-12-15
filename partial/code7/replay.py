"""Recompute the separation by individual support pairs and third supports.
Does not import the system generator, optimizer or its matrix formulas.
"""
if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")

import json
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from math import comb
from itertools import product

p=F(13,64)
count=int.bit_count
def words(A,B):
    meet=A&B
    C=meet
    while True:
        if count(C)%2==0:
            yield C,tuple(sorted([count(A),count(B),count((A^B)|C)]))+(count(C),)
        if not C:break
        C=(C-1)&meet

def D(i):return (0,i,i,0)
def H(i):return ('h',i)
s=json.loads(Path(__file__).with_name('dual.json').read_text())
scale=s['den']
eq=iter(map(lambda x:F(x,scale),s['eq']))
ge=iter(map(lambda x:F(x,scale),s['ge']))
assert all(x>=0 for x in s['ge'])
c=defaultdict(F)
v=next(eq)
c[D(0)]+=v
c['one']-=v*p**3
v,w=next(eq),next(eq)
c['one']-=v*p
for A in range(128):
    r=count(A)
    c[D(r)]+=(v+(21-4*r)*w)/p
c[D(1)]-=7*w/p**2
for i in range(8):
    A=2**i-1
    v=next(eq)
    c[D(i)]-=v/p
    for B in range(128):
        for _,k in words(A,B):c[k]+=v
for inc,j in product(range(2),range(7)):
    v=next(eq)
    A=((2**j-1)<<1)+inc
    c[D(count(A))]-=v/p
    for _,k in words(A,1):c[k]-=v/p
    for B in range(0,128,2):
        for _,k in words(A,B):c[k]+=4*v
assert next(eq,None) is None
for i in range(8):c[D(i)]+=next(ge)
v=next(ge)
for A in range(128):c[D(count(A))]+=v*(-1)**count(A)/p
for i in range(7):c[H(i)]+=next(ge)
v=next(ge)
c[D(1)]+=v/p**3
c[H(0)]-=v*F(7,100)/p**2
c['one']+=v*F(7,200)**2
v=next(ge)
c[H(0)]+=v/(4*p)
c[D(1)]+=v/(20*p*p)
for A in range(0,128,2):c[H(count(A))]-=v
assert next(ge,None) is None

def column(A,t,marked):
    sig=1
    for k in range(t):
        pos=1+int(marked)+2*k
        sign=((A>>pos)&1)-((A>>(pos+1))&1)
        sig*=sign
    sig*=(-1)**t
    if marked and A&2==0:return 0,0
    j=count(A>>1)-t-int(marked)
    return (A&1)*(7-int(marked)-2*t)+j,sig

U=iter(s['squares'])
for q,mark in [(0,False),(1,False),(2,False),(3,False),(0,True)]:
    for complement in [False,True]:
        mat=next(U)
        width=(7-int(mark)-2*q)*(1 if complement else 2)
        assert all(len(u)==width for u in mat)
        coeffs=[[sum(u[i]*u[j] for u in mat) for j in range(width)] for i in range(width)]
        tmp=defaultdict(int)
        col={A:column(A,q,mark) for A in range(0,128,1+int(complement))}
        for A,(i,x) in col.items():
            if not x:continue
            for B,(j,y) in col.items():
                if not y:continue
                val=coeffs[i][j]*x*y
                for R,k in words(A,B):
                    axis=-1 if mark and R&2 else 2
                    tmp[k]+=axis*val*(-4 if complement else 1)
                if A==B and complement:
                    tmp[H(count(A))]+=2*val
                    tmp[D(count(A))]+=2*val/p
        for k,r in tmp.items():c[k]+=F(r,2*scale**2)
assert next(U,None) is None
right=c.pop('one')
uncertainty=sum(16*abs(v) for v in c.values())
print('constant term',right)
print('absolute error bound',uncertainty)
print('separation',-right-uncertainty)
assert -right-uncertainty>F(99,100)
print('PASS independent subset expansion')
