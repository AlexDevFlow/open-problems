"""Upper drift certificate for a process dominating oriented bond percolation."""
import json
import numpy as np

K = 20
P = 6387
B = 10000
D = B**2
Q = B-P
FAIL = (D, B*Q, Q**2)
SCALE = 10**7


def mix(t, a, b):
    """Round (t*a+(D-t)*b)/D upwards, including for negative inputs."""
    return (t*a + (D-t)*b + D-1)//D


def means(v,k):
    # Evaluate E[v(Y_1,...,Y_k)] for every input n_0,...,n_k.
    # Low bits on the right, with Y_k and n_k least significant.
    a = np.repeat(v[:,None],2,axis=1)
    for _ in range(k):
        a = a.reshape(-1,2,2,a.shape[-1]//2)
        b = np.empty((len(a),2,2,a.shape[-1]),dtype=np.int64)
        for z in range(2):
            for w in range(2):
                b[:,z,w] = mix(FAIL[z+w],a[:,0,w],a[:,1,w])
        a = b.reshape(len(a),-1)
    return a.ravel()


def step(v,k):
    # A row's first occupied candidate at j gives displacement 1-2j.
    if v.dtype != np.int64 or v.shape != (1<<k,) or not 1 <= k <= K:
        raise ValueError("invalid input")
    if max(abs(int(v.min())),abs(int(v.max()))) > 1000*SCALE:
        raise OverflowError("potential out of range")
    a = means(v,k)
    tail = int(a[-1]) - (2*SCALE*FAIL[2])//(D-FAIL[2])
    prev = np.array([tail],dtype=np.int64)
    for j in range(k+1,0,-1):
        m = k+1-j
        t = (np.repeat(np.array([D,B*Q,B*Q,Q*Q],dtype=np.int64),2**(m-1))
             if m else np.array([B*Q,Q*Q],dtype=np.int64))
        val = a[(1<<j)-1::1<<j]  # n_j,...,n_k followed by j ones
        prev = mix(t,np.tile(prev,2)-2*SCALE,np.tile(val,2))
    return SCALE + mix(FAIL[1],prev[1<<k:]-2*SCALE,a[1<<k:])


def certify():
    v = np.zeros(2**K,dtype=np.int64)
    for i in range(200):
        y = step(v,K)
        bound = int((y-v).max())
        if bound < 0:
            return i+1, bound
        v = y-y[-1]
    raise ArithmeticError("strictly negative drift not certified")


if __name__ == "__main__":
    certify()
    print(json.dumps({"interval":["6387/10000","2/3"]}))
