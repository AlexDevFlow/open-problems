"""Enumerate all observed target strings directly on short strips."""
from itertools import product
from fractions import Fraction as F
import random

import numpy as np
from run import P,B,SCALE,step


def direct(bits,v):
    k = len(bits)
    state = (1,) + bits + (1,)*(2*k+3)
    q = 1-F(P,B)
    fail = [q**(state[i] + (state[i-1] if i else 0)) for i in range(len(state))]
    result = F(0)
    missing = F(1)
    for j in range(k+3):
        mass = missing*(1-fail[j]) if j <= k+1 else missing
        shift = 1-2*j
        if j==k+2:
            shift -= 2*q*q/(1-q*q)
        result += mass*shift*SCALE
        for ix,w in enumerate(product((0,1),repeat=k)):
            prob = mass
            for b,t in zip(w,fail[j+1:]):
                prob *= (1-t) if b else t
            result += prob*int(v[ix])
        missing *= fail[j]
    return result


if __name__ == '__main__':
    rng = random.Random(199)
    for k in range(1,6):
        v = np.array([rng.randint(-10*SCALE,10*SCALE) for _ in range(1<<k)],dtype=np.int64)
        out = step(v,k)
        for i,bits in enumerate(product((0,1),repeat=k)):
            err = int(out[i])-direct(bits,v)
            if not 0 <= err <= 2*k+4:
                raise ArithmeticError((k,i,err))
        print("checked every strip of width",k)
