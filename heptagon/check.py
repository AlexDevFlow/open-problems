"""Exact arithmetic audit of the heptagon proof's constants. Standard library only."""
from fractions import Fraction as Q

def chord_polynomial(r):
    return r**6 - 7*r**4 + 14*r**2 - 7

def run():
    # Three sign changes isolate the three positive roots by the degree in r^2.
    left = [Q(n,100000) for n in (86776,156366,194985)]
    right = [Q(1), Q(17,10), Q(2)]
    for i, (a,b) in enumerate(zip(left,right)):
        assert 0 < a < b and (not i or right[i-1] < a)
        assert chord_polynomial(a)*chord_polynomial(b) < 0
    regular_upper = Q(2,7)*sum(1/r for r in left)
    threshold = Q(6586,10000)
    assert regular_upper < threshold
    # (3/2)*6^(-1/3)-1/6 > threshold
    assert (Q(2,3)*(threshold+Q(1,6)))**3 < Q(1,6)
    # Minimum coefficient in the angular energy comparison.
    beta = Q(1,2)*(1+Q(1,4)/(4*Q(5,8)-1))
    v = (1-beta)/2
    energy = Q(1,8)*(1+Q(5,6)*v+Q(55,72)*v**2)
    centroid = Q(3,4)+beta/4
    assert beta == Q(7,12) and centroid == Q(43,48)
    assert energy > centroid/6
    print("regular row upper bound", regular_upper, "<", threshold)
    print("kernel minimum exceeds", threshold, "by exact cube comparison")
    print("second moment bound", beta, "centroid coefficient", centroid)
    print("energy coefficient", energy, "margin over centroid/6", energy-centroid/6)
    print("PASS for rational comparisons only")

if __name__ == '__main__':
    run()
