"""Cross-check via the Laplacian on one factor, using generic polynomial moments."""
from math import factorial
from collections import Counter
import run


def moment_terms(*linear):
    poly = Counter({(0,0,0): 1})
    for variables in linear:
        new = Counter()
        for powers,w in poly.items():
            for j in variables:
                p = list(powers)
                p[j] += 1
                new[tuple(p)] += w
        poly = new
    return [(a,b,c,coeff*factorial(a)*factorial(b)*factorial(c))
            for (a,b,c),coeff in poly.items()]


r,s,t = (1,2), (0,2), (0,1)
terms = [moment_terms(*args) for args in
         [(r,s,t), (s,t), (r,t), (r,s), (r,r,s), (t,t,s), (s,s,s), (s,s,r), (t,t,r), (r,r,r)]]


def check():
    den = run.DEN
    Z = run.CHARGE
    U = run.UNIT
    error = 0
    # Keep one ordering of the bra and both orderings of the ket.
    for i,j,k,p in run.TRIAL:
        for l,m,n,q in run.TRIAL:
            a = (m+n-l)*den//(2*U)
            b = (l+n-m)*den//(2*U)
            c = (l+m-n)*den//(2*U)
            for u,v in [(i+l,j+m),(j+l,i+m)]:
                w = k+n
                h = u*v*w
                xx, yy, zz = v*w, u*w, u*v
                powers = [[1,d,d*d,d**3] for d in [xx,yy,zz]]
                X,Y,W = powers
                R,ST,RT,RS,RRS,TTS,SSS,SSR,TTR,RRR = [
                    sum(f*X[d]*Y[e]*W[g] for d,e,g,f in poly) for poly in terms]
                coef = ((Z*Z-a*a-b*b-2*c*c)*R
                        - a*c*(RRS+TTS-SSS) - b*c*(SSR+TTR-RRR)
                        + 2*(den//U)*h*((a-Z)*ST+(b-Z)*RT+(2*c+den)*RS))
                error -= (-p*q*coef)//h**4
    if error >= 0:
        raise ArithmeticError("Laplacian cross-check failed")
    print("Laplacian upper sum:",error)


if __name__=='__main__':
    check()
