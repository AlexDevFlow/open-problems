"""Exact finite-instance audit of the general construction. No floating point."""
from witness import Witness
from fractions import Fraction
import sys


def require(test, *msg):
    if not test:
        raise ArithmeticError(msg)


def qubit_table(w):
    # Numerators with denominator 10 for 2x2 real symmetric effects.
    table = {}
    for y in w.Y:
        u,z,x = w.effect(y)
        require(0 <= u <= 10 and z*z+x*x <= min(u,10-u)**2, 'invalid POVM', y)
        n = [[u+z,x],[x,u-z]]
        for k in range(w.X):
            m = [[10,0],[0,0]] if k == 0 else [[5,5],[5,5]] if k == 1 else [[10,0],[0,10]]
            for a in range(w.A):
                ma = m if a == 0 else [[10*(i==j)-m[i][j] for j in range(2)] for i in range(2)] if a == 1 else [[0,0],[0,0]]
                # 20 <Phi+| M_a tensor N_1 |Phi+> = sum(M_a * N_1)/10.
                raw = sum(ma[i][j]*n[i][j] for i in range(2) for j in range(2))
                require(raw == 10*w.joint1(y,k,a), 'Born probability',y,k,a)
                require(sum(ma[i][i] for i in range(2)) == w.alice(k,a), 'Alice marginal')
                table[y,k,a] = raw//10
    return table


def score(w, q):
    # Return 20 times the Bell score of the entangled component.
    if w.X == 2:
        s = 20 + 10*(w.A-2) - 10
        for y in w.Y:
            if y == (0,0):
                s += sum(q[y,k,a] for k in range(2) for a in range(1,w.A))-sum(q[y,0,a] for a in range(w.A))
            else:
                s += q[y,1,y[1]]-q[y,0,y[0]]
        return s
    return 20 + sum(sum(q[y,k,a] for k,c in enumerate(y) if c>=0 for a in range(w.A) if a != c)
                    -sum(q[y,0,a] for a in range(w.A)) for y in w.Y)


def check(X,A,B):
    w = Witness(X,A,B)
    q = qubit_table(w)
    require(score(w,q) == -4, 'expected Bell violation')
    for f in w.F:
        g = 1 if X > 2 else 1 + (A-2)*(f[0]!=0) - (f[1]!=0)
        require(g + sum(min(0,w.ell(y,f)) for y in w.Y) == 0, 'local bound', f)
        require(w.base*g + sum(w.baseline(y,f)*w.ell(y,f) for y in w.Y) == 0, 'saturation', f)
    for omit in w.Y:
        v = w.signed(omit)
        require(sum(v.values()) == 20 and all(abs(m)<=60 for m in v.values()), 'total', omit)
        for k in range(X):
            for a in range(A):
                require(sum(m for f,m in v.items() if f[k]==a)==w.alice(k,a), 'Alice',omit,k,a)
        for y in w.Y:
            if y == omit:
                continue
            t = w.signed1(y, v)
            for f in v.keys() | t.keys():
                m = w.baseline(y,f) + t.get(f,0)
                require(0 <= m <= w.base+v.get(f,0), 'positivity',omit,y,f)
            for k in range(X):
                for a in range(A):
                    require(sum(m for f,m in t.items() if f[k]==a) == q[y,k,a], 'joint',omit,y,k,a)
    # Independent end-to-end reconstruction of the mixed table on small examples.
    if w.K <= 20:
        for omit in w.Y:
            hidden = list(w.local_model(omit))
            require(sum(p for f,p,resp in hidden)==1 and all(p>0 and all(0<=r<=1 for r in resp.values()) for f,p,resp in hidden),'weights')
            for y in w.Y:
                if y==omit:
                    continue
                for k in range(X):
                    for a in range(A):
                        fs = [f for f in w.F if f[k]==a]
                        prob1 = Fraction(sum(w.baseline(y,f) for f in fs)+q[y,k,a],w.den)
                        alice = Fraction(w.base*len(fs)+w.alice(k,a),w.den)
                        require(sum(p*resp[y] for f,p,resp in hidden if f[k]==a)==prob1,'outcome 1')
                        require(sum(p*(1-resp[y]) for f,p,resp in hidden if f[k]==a)==alice-prob1,'outcome 0')
    print(f'PASS X={X} A={A} B={B}  K={w.K}  F={Fraction(-4,w.den)}  all {w.K} deletions')


if __name__ == '__main__':
    if len(sys.argv)>1:
        check(*map(int,sys.argv[1:]))
    else:
        for triple in [(2,2,2),(2,3,4),(2,5,2),(2,8,7),(3,2,2),(3,3,3),(3,4,2),(4,2,3),(4,3,2),(5,2,2),(6,2,2),(7,2,2)]:
            check(*triple)
