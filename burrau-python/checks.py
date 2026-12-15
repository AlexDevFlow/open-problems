"""Regression checks that deliberately spoil each class of terminal hypothesis."""

from pathlib import Path
import re
from run import verify

record = Path(__file__).with_name("certificate.log").read_text()
verify(record)
for label, broken in [
    ("time", re.sub(r"tick=\d+", "tick=1", record)),
    ("position radius", re.sub(r"E=\d+", "E=" + str(2**1500), record)),
    ("velocity radius", re.sub(r"F=\d+", "F=" + str(2**1500), record)),
    (
        "radial direction",
        re.sub(r"v=(-?\d+)", lambda m: "v=" + str(-int(m[1])), record),
    ),
    (
        "orbital handedness",
        re.sub(
            r"axis 1 q=(-?\d+) v=(-?\d+)",
            lambda m: f"axis 1 q={-int(m[1])} v={-int(m[2])}",
            record,
        ),
    ),
    ("missing body", re.sub(r"body 3 axis 0 .*", "", record)),
]:
    try:
        verify(broken)
    except (ValueError, ArithmeticError):
        print("Rejected", label)
    else:
        raise AssertionError(label)

from fractions import Fraction as F
import random
from run import tail, poly_mul, S, K, transport, np, B

rng = random.Random(28)
for t in range(100):
    a = [rng.randrange(-S, S) for _ in range(rng.randrange(1, 34))]
    b = [rng.randrange(-S, S) for _ in range(rng.randrange(1, 34))]
    k = rng.randrange(0, 39)
    assert tail(a, b, k) == sum(
        abs(x * y) for i, x in enumerate(a) for j, y in enumerate(b) if i + j >= k
    )
    a = (a + [0] * K)[:K]
    b = (b + [0] * K)[:K]
    c, e = poly_mul((a, 0), (b, 0))
    exact = [0] * (2 * K)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            exact[i + j] += x * y
    for i, x in enumerate(c):
        exact[i] -= x * S
    assert sum(map(abs, exact)) <= e * S
print("100 integer polynomial product and tail checks passed.")


def sample(shape):
    return np.array(
        [rng.randrange(-S // 64, S // 64) for _ in range(int(np.prod(shape)))],
        dtype=object,
    ).reshape(shape)


for cols in (12, 24, 36):
    h = B // 11
    A, V, J = sample((6, cols)), sample((6, cols)), sample((K, 6, 6))
    a, v, err = transport(A, V, J, 0, h)
    r = [A, V * h // B]
    for k in range(K):
        u = sum(J[i] @ r[k - i] for i in range(k + 1))
        r.append(u // (S * (k + 1) * (k + 2)))
    assert np.array_equal(a, sum(r))
    assert np.array_equal(v, sum(k * x for k, x in enumerate(r)) * B // h)
    # Sum the absolute residual coefficients by component, in units of S.
    loss = abs(r[1] * B - V * h) * B
    for k in range(2 * K + 1):
        u = sum(J[i] @ r[k - i] for i in range(K) if 0 <= k - i < len(r))
        if k < K:
            u -= S * (k + 1) * (k + 2) * r[k + 2]
        loss += abs(u)
    assert 2 * max(map(sum, loss)) <= err * S
print(
    "Transport endpoints and full residual independently checked for 12, 24 and 36 columns."
)


def box(text):
    t, p, e, f = map(
        int, re.search(r"tick=(\d+) P=(\d+) E=(\d+) F=(\d+)", text).groups()
    )
    vals = []
    for q, v in re.findall(r"q=(-?\d+) v=(-?\d+)", text):
        vals.extend(
            (F(int(x) - r, 2**p), F(int(x) + r, 2**p)) for x, r in ((q, e), (v, f))
        )
    assert len(vals) == 12
    return t, vals


cpp = Path(__file__).parent.parent / "burrau" / "certificate.log"
if cpp.exists():
    t0, b0 = box(cpp.read_text())
    t1, b1 = box(record)
    assert t0 == t1
    assert all(max(x, y) <= min(u, v) for (x, u), (y, v) in zip(b0, b1))
    print(
        "All 12 final coordinate intervals overlap the C++ result at the same exact tick."
    )
