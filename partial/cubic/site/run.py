"""Rational upper weights for initial segments of shortest open paths in Z^3."""
from fractions import Fraction as F
from functools import lru_cache
import json
import numpy as np

P = F("0.26")
Q = 1-P
M = 9
SCALE = 10**8

def move(x,d):
 z=list(x)
 z[d//2]+=1-2*(d%2)
 return tuple(z)
def canon(steps):
 dct={}
 res=[]
 for d in steps:
  a=d//2
  if a not in dct:dct[a]=len(dct)*2+(d%2)
  res.append(dct[a]^(d%2))
 return tuple(res)
def graph(m):
 states=[()]
 idx={():0}
 rows=[]
 for s in states:
  v=[(0,0,0)]
  adj={}
  for d in s:v.append(move(v[-1],d))
  for j,u in enumerate(v):
   for t in range(6):adj.setdefault(move(u,t),[]).append(j)
  row=[]
  for d in range(6):
   y=move(v[-1],d)
   if y in v:continue
   n=len(v)
   touches=adj[y]
   if len(touches)>1:continue
   load=0
   for t in range(6):
    X=move(y,t)
    if X in v or X not in adj:continue
    contacts=adj[X]
    gap=n-contacts[-1]
    if gap<=4:
     load+=1
     if len(contacts)<2 or contacts[-1]-contacts[-2]>4:load+=1
   a=canon((s+(d,))[-m:])
   if a not in idx:idx[a]=len(states);states.append(a)
   row.append((idx[a],load))
  rows.append(row)
 return rows

@lru_cache(None)
def weight(load):
    # Smallest integer t with (t / SCALE)^6 >= P^6 Q^load.
    value = P**6 * Q**load * SCALE**6
    lo,hi = 0,SCALE
    while lo+1 < hi:
        mid = (lo+hi)//2
        if mid**6 >= value:
            hi = mid
        else:
            lo = mid
    return hi

def certify():
    if (1-P/2)**3 > Q: raise ArithmeticError("two contacts")
    rows = graph(M)
    dest = np.zeros((len(rows),6),dtype=np.int64)
    mult = np.zeros_like(dest)
    for i,row in enumerate(rows):
        for slot,(j,*args) in enumerate(row):
            dest[i,slot] = j
            mult[i,slot] = weight(*args)
    if int(mult.min()) < 0 or int(mult.max()) > SCALE:
        raise ArithmeticError("weight range")
    x = np.full(len(rows),SCALE,dtype=np.int64)
    # Store successive upper bounds on weighted continuation sums.
    for step in range(1,151):
        if int(x.max()) > 100*SCALE:
            raise OverflowError("unsafe next product")
        y = ((mult*x[dest]).sum(axis=1) + SCALE-1)//SCALE
        if np.all(y < x):
            return len(rows),step,int((x-y).min())
        x = np.maximum(y,1000)
    raise ArithmeticError("no contraction found")


if __name__ == "__main__":
    certify()
    print(json.dumps({"interval":["0.26","0.5"]}))
