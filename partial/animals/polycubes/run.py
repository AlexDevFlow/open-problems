"""Exact renewal test for fixed polycubes. See README for the combinatorial proof."""
from fractions import Fraction as F
import json

# TOTAL[1:] from The On-Line Encyclopedia of Integer Sequences, https://oeis.org/A001931
# © OEIS Foundation Inc. Counts under https://creativecommons.org/licenses/by-sa/4.0/
# Values unchanged. Index zero is a placeholder for one-based indexing.
TOTAL = [
    0,
    1,
    3,
    15,
    86,
    534,
    3481,
    23502,
    162913,
    1152870,
    8294738,
    60494549,
    446205905,
    3322769321,
    24946773111,
    188625900446,
    1435074454755,
    10977812452428,
    84384157287999,
    651459315795897,
    5049008190434659,
    39269513463794006,
    306405169166373418,
]
CHOICES = 3
LIMIT = 19
LOWER = "6.92311307"
UPPER = "9.3835"  # Literature bound, see README.


def eligible(a):
    return a[:]


def irreducibles(a):
    d = eligible(a)
    b = [0] * len(d)
    for n in range(1, len(d)):
        b[n] = d[n] - CHOICES * sum(b[j]*d[n-j] for j in range(1, n))
        if b[n] < 0:
            raise ArithmeticError("negative coefficient")
    return b


def check(limit, target):
    b = irreducibles(TOTAL[:limit+1])
    if len(b) != limit+1:
        raise ArithmeticError("missing count")
    r = F(target)
    # Horner evaluation of CHOICES * sum b[n] / r**n
    value = F(0)
    for bn in reversed(b[1:]):
        value = (value + CHOICES * bn) / r
    if value <= 1:
        raise ArithmeticError("bound not established")
    return value


if __name__ == "__main__":
    check(LIMIT, LOWER)
    print(json.dumps({"interval": [LOWER, UPPER]}))
