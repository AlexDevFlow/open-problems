"""Recompute the transfer inequality with exact integer operations for each state."""
import runpy
from pathlib import Path
from fractions import Fraction as F

for kind in ['bond','site']:
    run = runpy.run_path(str(Path(__file__).parent/kind/'run.py'))
    rows = run['graph'](9)
    m,step,margin = run['certify']()
    scale = run['SCALE']
    p = run['P']
    q = 1-p
    g = 1-p*p/(1+p)
    estimates = {}
    for row in rows:
        for j,*w in row:
            key = tuple(w)
            if key in estimates: continue
            t = run['weight'](*w)
            if kind=='bond':
                a,b,c = key
                ratio = p*q**a*((1+g)/2)**b*g**c
                power = 1
            else:
                ratio = p**6*q**w[0]
                power = 6
            if not F(t-1,scale)**power < ratio <= F(t,scale)**power:
                raise ArithmeticError(key)
            estimates[key] = t
    matrix = [[(j,estimates[tuple(w)]) for j,*w in row] for row in rows]
    x = [scale]*len(matrix)
    for it in range(step):
        y = [-((-sum(x[j]*t for j,t in row))//scale) for row in matrix]
        gap = min(a-b for a,b in zip(x,y))
        if gap>0:break
        x = [max(u,1000) for u in y]
    if not (len(rows)==m and gap==margin and gap>0):
        raise ArithmeticError(kind)
    print(kind,m,step,gap,len(estimates),'different weights')
