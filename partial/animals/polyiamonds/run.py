"""Exact renewal test for fixed polyiamonds. See README for the combinatorial proof."""
from fractions import Fraction as F
import json

# TOTAL[1:] from The On-Line Encyclopedia of Integer Sequences, https://oeis.org/A001420
# © OEIS Foundation Inc. Counts under https://creativecommons.org/licenses/by-sa/4.0/
# Values unchanged. Index zero is a placeholder for one-based indexing.
TOTAL = [
    0,
    2,
    3,
    6,
    14,
    36,
    94,
    250,
    675,
    1838,
    5053,
    14016,
    39169,
    110194,
    311751,
    886160,
    2529260,
    7244862,
    20818498,
    59994514,
    173338962,
    501994070,
    1456891547,
    4236446214,
    12341035217,
    36009329450,
    105229462401,
    307942754342,
    902338712971,
    2647263986022,
    7775314024683,
    22861250676074,
    67284446545605,
    198214729430994,
    584439943107748,
    1724665203979836,
    5093434042872294,
    15053558945238166,
    44521869233046747,
    131764274746623618,
    390209282091660817,
    1156271319511222890,
    3428243851059071792,
    10170021606617062092,
    30185576357912854854,
    89638467588131276054,
    266316031025897652002,
    791588201780520478260,
    2353922513181100648048,
    7002741498223502133792,
    20841060277596144244446,
    62049806988299870226456,
    184809160446574540356778,
    550633812416956110450696,
    1641167126237394780804458,
    4893142168882883602047972,
    14593611643638701475828219,
    43538430128312213641221102,
    129931105423136465757345880,
    387864007832776437943416162,
    1158157489920023082651029625,
    3459183249840776065090197424,
    10334596819468361754858559890,
    30883315424482772009364074195,
    92312659826727115613777214819,
    275995688697147821120388899585,
    825360885842983560010493834969,
    2468783621745427137367974848117,
    7386128647683127584488035530328,
    22102564476279407636273464326490,
    66154257908909010874896059091279,
    198043122493458453529791815751245,
    592988333797578245954808147666097,
    1775884216384559876692792048399568,
    5319404853729116558903334777867316,
    15936363137225733301433441827683823,
]
CHOICES = 1
LIMIT = 75
LOWER = "2.86307360"
UPPER = "3.58"


def eligible(a):
    # W has minimum B and maximum A. D has minimum A and maximum B.
    w, d = [0] * len(a), [0] * len(a)
    for n in range(2, len(a)):
        w[n] = a[n] - 2*w[n-1] - w[n-2] - int(n == 2)
        d[n] = w[n-2] + int(n == 2)
        if not 0 <= d[n] <= a[n] or w[n] < 0:
            raise ArithmeticError("invalid endpoint split")
    return d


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


# Unit directions at successive 60-degree angles in a triangular basis.
V = ((1,0), (0,1), (-1,1), (-1,0), (0,-1), (1,-1))
HISTORY = 15


def legal(turns):
    """Test a root-to-node fragment, starting with the east edge."""
    x = y = direction = 0
    blocked = set()
    for turn in (0,) + turns:
        direction = (direction + turn) % 6
        dx, dy = V[direction]
        dest = x + dx, y + dy
        if dest in blocked:
            return False
        blocked.add((x,y))
        # Processing a vertex discovers all its still unclaimed neighbors.
        for j in range(direction % 2, 6, 2):
            u,v = V[j]
            blocked.add((x+u, y+v))
        x,y = dest
    return True


def transitions():
    states = [()]
    index = {(): 0}
    graph = []
    for state in states:
        row = []
        for turn in (-1,1):
            t = state + (turn,)
            if not legal(t):
                continue
            t = t[-HISTORY:]
            t = min(t, tuple(-a for a in t))
            if t not in index:
                index[t] = len(states)
                states.append(t)
            row.append(index[t])  # Retain multiplicity when children coincide.
        graph.append(row)
    return graph


def upper_check():
    # Bound Y_i = 1 + (1/r) product of Y_j over legal child slots.
    r = F(UPPER)
    scale = 10**9
    graph = transitions()
    # Pad the rows with a constant-one slot.
    rows = [row + [-1]*(2-len(row)) for row in graph]
    y = [scale] * (len(rows)+1)
    den = scale * r.numerator
    num = r.denominator
    for step in range(2500):
        z = [scale + (num*y[i]*y[j] + den-1)//den for i,j in rows] + [scale]
        if z == y:
            # Independent final test by clearing denominators in the original rows.
            from math import prod
            for k, row in enumerate(graph):
                if (y[k]-scale)*r.numerator*scale**len(row) < (
                        r.denominator*scale*prod(y[j] for j in row)):
                    raise ArithmeticError("supersolution inequality failed")
            return len(rows), step+1, y[0]
        if z[0] > 100*scale:
            break
        y = z
    raise ArithmeticError("no finite supersolution found")


if __name__ == "__main__":
    upper_check()
    check(LIMIT, LOWER)
    print(json.dumps({"interval": [LOWER, UPPER]}))
