"""Independent rational interval calculations on the terminal box."""
from fractions import Fraction as F
import re
import sys
from pathlib import Path


def add(a,b):
    return a[0]+b[0], a[1]+b[1]


def mul(a,b):
    values = [i*j for i in a for j in b]
    return min(values), max(values)


def scale(k,a):
    return mul((k,k),a)


def dot(a,b):
    return add(mul(a[0],b[0]),mul(a[1],b[1]))


def verify(text):
    rows = re.findall(r"^body (\d) axis (\d) q=(-?\d+) v=(-?\d+)$",text,re.M)
    if len(rows) != 6:
        raise ValueError("need a complete terminal enclosure")
    meta = re.findall(r"^tick=(\d+) P=(\d+) E=(\d+) F=(\d+)$",text,re.M)
    (tick,P,E,V), = [tuple(map(int,m)) for m in meta]
    H = 2**P
    q,v = {},{}
    for row in rows:
        i,j,x,y = map(int,row)
        q[i,j] = F(x-E,H), F(x+E,H)
        v[i,j] = F(y-V,H), F(y+V,H)

    def combine(src,weights):
        out = []
        for j in (0,1):
            t = (F(0),F(0))
            for i,k in enumerate(weights,1):
                t = add(t,scale(k,src[i,j]))
            out.append(t)
        return out

    outer,inner = (1,F(-4,9),F(-5,9)),(0,-1,1)
    X = combine(q,outer)
    U = combine(v,outer)
    Y = combine(q,inner)
    W = combine(v,inner)
    R2,r2,dotprod = dot(X,X),dot(Y,Y),dot(X,U)
    J = add(mul(Y[0],W[1]),scale(-1,mul(Y[1],W[0])))
    if not (tick >= 62*2**40 and R2[0]>64 and 0<r2[0]<=r2[1]<4 and
            dotprod[0]>0 and dotprod[0]**2>F(169,25)*R2[1] and J[1]<F(-3,10)):
        raise ArithmeticError("terminal box fails test")
    if not (F(169,25)-F(24,6)>F(9,4)
            and F(9,8)*F(9,4)-10-F(27,6)>F(-769,60)
            and F(12,6**2)/F(3,2)<F(3,10)):
        raise ArithmeticError("escape inequalities failed")
    # Conserved quantities must lie in the terminal intervals.
    from math import isqrt
    mass = (3,4,5)
    def contains(a,value):
        if not a[0] <= value <= a[1]:
            raise ArithmeticError("conservation law failed")
    for x in combine(q,mass)+combine(v,mass):
        contains(x,0)
    angular = energy = (F(0),F(0))
    for i,mi in enumerate(mass,1):
        cv = [v[i,0],v[i,1]]
        energy = add(energy,scale(F(mi,2),dot(cv,cv)))
        angular = add(angular,scale(mi,add(mul(q[i,0],v[i,1]),scale(-1,mul(q[i,1],v[i,0])))))
        for j in range(1,i):
            delta = [add(q[i,k],scale(-1,q[j,k])) for k in range(2)]
            lo,hi = dot(delta,delta)
            if lo <= 0:
                raise ArithmeticError("distance interval contains zero")
            S = 10**80
            # A downward and an upward enclosure for the reciprocal distance.
            inv = (F(isqrt(S*S // hi),S), F(1+isqrt(S*S // lo),S))
            energy = add(energy,scale(-mi*mass[j-1],inv))
    contains(angular,0)
    contains(energy,F(-769,60))
    print("Center of mass, momentum, angular momentum and energy checks passed.")
    print("Terminal comparisons passed at T =",F(tick,2**40))
    for name,pair in [('R^2',R2),('r^2',r2),('X dot U',dotprod),('J',J)]:
        lo,hi = pair
        print(name, '[',lo*10**8//1,',',-((-hi*10**8)//1),'] / 10^8')


if __name__ == '__main__':
    verify(Path(sys.argv[1]).read_text())
