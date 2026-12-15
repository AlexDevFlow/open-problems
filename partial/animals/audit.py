"""Enumerate translation classes, find seams geometrically and check renewal counts."""
from fractions import Fraction as F
from pathlib import Path
from runpy import run_path
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def neighbors(kind, v):
    if kind == 'polycubes':
        for j in range(3):
            for d in (-1, 1):
                yield tuple(x + d*(i == j) for i, x in enumerate(v))
    elif kind == 'polyhexes':
        x,y = v
        for dx,dy in [(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)]:
            yield x+dx,y+dy
    else:
        x,t = v
        yield x,t+1
        yield x,t-1
        yield (x+1,t-1) if t%2 else (x-1,t+1)


def normalize(kind, points):
    first = min(points)
    if kind == 'polyiamonds':
        first = first[0], first[1] - first[1]%2
    return tuple(sorted(tuple(x-y for x,y in zip(p,first)) for p in points))


def accepts(kind, points):
    return kind != 'polyiamonds' or (points[0][1]%2 == 0 and points[-1][1]%2 == 1)


def seam(kind, points):
    rows = {}
    for p in points:
        rows.setdefault(sum(p) if kind == 'polycubes' else p[0], []).append(p)
    for i in sorted(rows)[:-1]:
        a,b = rows[i], rows[i+1]
        pairs = [(p,q) for p in a for q in b if q in neighbors(kind,p)]
        if len(pairs) != 1:
            continue
        p,q = pairs[0]
        if kind == 'polycubes':
            j = next(k for k in range(3) if q[k] != p[k])
            key = lambda v: (v[j],v)
        elif kind == 'polyhexes':
            sign = 1 if q[1] > p[1] else -1
            key = lambda v: sign*v[1]
        else:
            key = lambda v:v[1]
        if max(a,key=key) == p and min(b,key=key) == q:
            return True
    return False


def audit(kind, stop):
    directory = ROOT/kind
    params = run_path(str(directory/'run.py'))
    counts = params['TOTAL']
    d = params['eligible'](counts)
    b = params['irreducibles'](counts)
    shapes = {((0,0,0),)} if kind == 'polycubes' else {((0,0),)}
    if kind == 'polyiamonds':
        shapes.add(((0,1),))
    for n in range(1,stop+1):
        chosen = [s for s in shapes if accepts(kind,s)]
        actual = len(shapes),len(chosen),sum(not seam(kind,s) for s in chosen)
        if actual != (counts[n],d[n],b[n]):
            raise ValueError((kind,n,actual,counts[n],d[n],b[n]))
        if n < stop:
            shapes = {normalize(kind, s+(v,)) for s in shapes
                      for p in s for v in neighbors(kind,p) if v not in s}
    print(kind, "matched totals, eligible and irreducibles through", stop)
    limit = params['LIMIT']
    for n in [limit]+([22] if kind=='polycubes' else []):
        target = params['LOWER'] if n==limit else '7.06747489'
        value = params['check'](n,target)
        r = F(target)
        # Clear all denominators and evaluate in reverse order.
        lhs = params['CHOICES'] * sum(b[j]*r.denominator**j*r.numerator**(n-j)
                                       for j in range(1,n+1))
        if not lhs > r.numerator**n or value != F(lhs,r.numerator**n):
            raise ArithmeticError(kind)
        print("  n =",n,"target",target,"excess in parts per billion (floor)",
              (value-1)*10**9//1)
    output = subprocess.check_output([sys.executable,'-I',str(directory/'run.py')])
    if json.loads(output) != json.loads((directory/'claim.json').read_text()):
        raise ValueError("claim mismatch")


if __name__ == '__main__':
    for name,n in [('polycubes',7),('polyhexes',8),('polyiamonds',10)]:
        audit(name,n)
