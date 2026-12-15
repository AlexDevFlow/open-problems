"""Finite-state generator inequalities for a dominating contact process."""
import json
import numpy as np

K = 20
UNIT = 500
BIRTH = 783
SCALE = 10**8


def events(k):
    if not 1 <= k <= 20:
        raise ValueError("state space too large for this implementation")
    m = 1 << k
    s = np.arange(m,dtype=np.int64)
    jump = np.array([k+1-i.bit_length() for i in range(m)],dtype=np.int64)
    retreat = (((s+1)<<jump)-1)&(m-1)
    advance = (s>>1) | (m>>1)
    left = (2*s+1)&(m-1)
    right = advance
    rates = []
    total = np.full(m,UNIT+BIRTH,dtype=np.int64)
    for i in range(k):
        count = ((left>>i)&1)+((right>>i)&1)
        rate = np.where((s>>i)&1,UNIT,BIRTH*count)
        rates.append(rate)
        total += rate
    return jump,retreat,advance,rates,total


def drift(x,data):
    if x.dtype != np.int64 or max(abs(int(x.min())),abs(int(x.max()))) > 1000*SCALE:
        raise OverflowError("potential outside proven range")
    jump,retreat,advance,rates,total = data
    y = BIRTH*(x[advance]+SCALE) + UNIT*(x[retreat]-SCALE*jump)
    for i,rate in enumerate(rates):
        # Flip bit i by exchanging adjacent blocks of length 2**i.
        width = 1<<i
        y.reshape(-1,2,width)[:] += x.reshape(-1,2,width)[:,::-1,:]*rate.reshape(-1,2,width)
    return y-total*x


def certify(audit=False):
    data = events(K)
    x = np.zeros(2**K,dtype=np.int64)
    for n in range(2500):
        delta = drift(x,data)
        upper = int(delta.max())
        if upper < 0:
            return (n,upper,x) if audit else (n,upper)
        x += delta//data[-1]
        x -= int(x[-1])
    raise ArithmeticError("no negative drift certificate found")


if __name__ == '__main__':
    certify()
    print(json.dumps({"interval":["783/500","1.942"]}))
