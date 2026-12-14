"""Verify the (3,5,2,2) example by expanding every hidden response."""
from fractions import Fraction as F
from itertools import product
from witness import Witness
from check import require

w = Witness(3, 2)
require(w.Y == [(-1,0,1), (1,-1,0), (0,1,-1), (0,0,0), (1,1,1)])
# Each row is 20 times P_Q(a=0,b=1 | x,y), followed by 20 P_Q(b=1|y).
raw = [(0,0,0,0), (10,10,20,20), (8,1,10,10), (8,9,10,10), (0,0,0,0)]
p = {}
for k,y in enumerate(w.Y):
    for x,a,b in product(range(3),range(2),range(2)):
        a_total = (10,10,20)[x]
        if a:
            a_total = 20-a_total
        joint = raw[k][x] if a == 0 else raw[k][-1] - raw[k][x]
        if not b:
            joint = a_total - joint
        for f in w.F:
            if f[x] != a:
                continue
            misses = sum(t != -1 and t != v for t,v in zip(y,f))
            ones = (640,320,0,0)[misses]
            joint += ones if b else 640-ones
        p[x,k,a,b] = F(joint,5140)


def functional(table):
    value = F(1)
    for k,y in enumerate(w.Y):
        value -= sum(table[0,k,a,1] for a in range(2))
        value += sum(table[x,k,1-t,1] for x,t in enumerate(y) if t != -1)
    return value


scores = []
for f in product(range(2),repeat=3):
    for g in product(range(2),repeat=5):
        d = {(x,k,a,b): int(f[x]==a and g[k]==b) for x,k,a,b in p}
        scores.append(functional(d))
require(len(scores)==256 and min(scores)==0)
require(functional(p)==F(-1,1285))
print('All 256 deterministic strategies have score >= 0. Quantum score:',functional(p))
for omit in range(5):
    idx = [k for k in range(5) if k != omit]
    q = {key:F(0) for key in p if key[1]!=omit}
    total = F(0)
    for f,prob,cond in w.local_model(w.Y[omit]):
        for g in product(range(2),repeat=4):
            weight = prob
            for k,b in zip(idx,g):
                r = cond[w.Y[k]]
                weight *= r if b else 1-r
            require(weight >= 0)
            total += weight
            for k,b in zip(idx,g):
                for x,a in enumerate(f):
                    q[x,k,a,b] += weight
    require(total==1 and all(q[key]==p[key] for key in q))
    print('Omit',omit+1,'- 128 weights normalized, all 48 entries reproduced exactly.')
