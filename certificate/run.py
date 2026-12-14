"""Rational bounds for the monomer-dimer entropy of the honeycomb lattice."""
from fractions import Fraction as F
import json
import numpy as np

L = 35
BASE = 1 << L
MASK = BASE - 1
SCALE = 103
PREC = 100
CHUNK = 16384


def apply(v, m):
    """Apply one column and rotate one bit. Input has three base-2^35 limbs."""
    n = 4**m
    if not (1 <= m <= 12 and v.shape == (3, n) and v.dtype == np.uint64):
        raise ValueError('bad state')
    if int(v.max()) > MASK or 5**m * BASE >= 1 << 64:
        raise ArithmeticError('limb overflow risk')
    a = v.copy()
    # Tensor product of the pair matrices with the output digits reversed.
    for j in range(m):
        p, q, r, s = a.reshape(-1, 4, 4**j).transpose(1, 0, 2)
        q += p
        r += p
        s += q
        s += r
    # Undo the digit reversal and rotate the bit string to the left.
    return a.reshape(3, 2, n//2)[:, ::-1, ::-1].transpose(0, 2, 1).copy().reshape(3, n)


def unpack(v, i):
    return int(v[0, i]) + (int(v[1, i]) << L) + (int(v[2, i]) << (2*L))


def rescale(a):
    """Build a test vector by discarding low bits. Certification is separate."""
    shift = unpack(a, 0).bit_length() - 1 - SCALE
    if not 0 < shift < L:
        raise ArithmeticError('unexpected scale')
    for start in range(0, a.shape[1], CHUNK):
        p, q, r = a[:, start:start+CHUNK]
        q += p >> L
        r += q >> L
        p &= MASK
        q &= MASK
        lo = (1 << shift)-1
        p[:] = (p >> shift) + ((q & lo) << (L-shift))
        q[:] = (q >> shift) + ((r & lo) << (L-shift))
        r >>= shift
    return a


def ratios(v, a):
    """With a=Tv, bound all component ratios by Python integer division."""
    lower = None
    upper = 0
    for i in range(0, v.shape[1], CHUNK):
        sl = slice(i, i+CHUNK)
        for p,q,r,s,t,u in zip(*v[:, sl].tolist(), *a[:, sl].tolist()):
            den = p + (q << L) + (r << (2*L))
            if den <= 0:
                raise ArithmeticError('test vector is not positive')
            num = s + (t << L) + (u << (2*L))
            z = (num << PREC) // den
            if lower is None or z < lower:
                lower = z
            if z >= upper:
                upper = z+1
    return lower, upper


def radius(m, steps=40):
    v = np.zeros((3, 4**m), dtype=np.uint64)
    v[2].fill(1 << (SCALE-2*L))
    for _ in range(steps):
        v = rescale(apply(v, m))
    return ratios(v, apply(v, m))


def series(t, n=36):
    """Bound log((1+t)/(1-t)) with a geometric tail."""
    if not 0 <= t <= F(1,3):
        raise ValueError('argument out of range')
    s = sum(2*t**(2*k+1)/(2*k+1) for k in range(n))
    return s, s+2*t**(2*n+1)/((2*n+1)*(1-t*t))


def log_bound(z, side):
    k = z.bit_length()-1-PREC
    if k < 0:
        raise ValueError('expected a ratio at least one')
    d = 1 << (PREC+k)
    return k*series(F(1,3))[side]+series(F(z-d,z+d))[side]


def enclose(m, prev, cur):
    return ((log_bound(cur[0],0)-log_bound(prev[1],1))/2,
            log_bound(cur[1],1)/(2*m))


def decimal(x, up, places=25):
    power = 10**places
    n = x.numerator * power
    z = -((-n)//x.denominator) if up else n//x.denominator
    if not 0 < z < power:
        raise ValueError('bad endpoint')
    return '0.'+str(z).zfill(places)


def result(m=12):
    l, h = enclose(m, radius(m-1), radius(m))
    if not 0 < l < h < 1:
        raise ArithmeticError('inconsistent bounds')
    return {'interval': [decimal(l, False), decimal(h, True)]}


if __name__ == '__main__':
    print(json.dumps(result()))
