"""Exact renewal test for fixed polyhexes. See README for the combinatorial proof."""
from fractions import Fraction as F
import json

# TOTAL[1:] from The On-Line Encyclopedia of Integer Sequences, https://oeis.org/A001207
# © OEIS Foundation Inc. Counts under https://creativecommons.org/licenses/by-sa/4.0/
# Values unchanged. Index zero is a placeholder for one-based indexing.
TOTAL = [
    0,
    1,
    3,
    11,
    44,
    186,
    814,
    3652,
    16689,
    77359,
    362671,
    1716033,
    8182213,
    39267086,
    189492795,
    918837374,
    4474080844,
    21866153748,
    107217298977,
    527266673134,
    2599804551168,
    12849503756579,
    63646233127758,
    315876691291677,
    1570540515980274,
    7821755377244303,
    39014584984477092,
    194880246951838595,
    974725768600891269,
    4881251640514912341,
    24472502362094874818,
    122826412768568196148,
    617080993446201431307,
    3103152024451536273288,
    15618892303340118758816,
    78679501136505611375745,
    396658618080234793950206,
    2001232317628022658203349,
    10103836183314489605735070,
    51046672861235124190631667,
    258063337786459258279344114,
    1305417245856690662912152269,
    6607298985024639624903163419,
    33460963467529713458350419245,
    169543788582768431534598929547,
    859496482176765849253640160036,
    4359288232974777294574313228655,
]
CHOICES = 2
LIMIT = 46
LOWER = "4.93028961"
UPPER = "5.9047"  # Literature bound, see README.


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
