"""Integer residual enclosures for the Pythagorean triple, with blockwise linear transport."""

import math
import time
import numpy as np
import re
from fractions import Fraction as F

B = 1 << 40
m = (3, 4, 5)
pairs = ((0, 1), (1, 2), (2, 0))


def up(x, y):
    return -(-x // y)


def need(x):
    if not x:
        raise ArithmeticError("enclosure failed")


def l1(a):
    return sum(map(abs, a))


def tail(a, b, k):
    """Sum absolute products for index pairs whose sum is at least k."""
    total = part = 0
    j = len(b)
    for i, x in enumerate(a):
        while j and j + i > k:
            j -= 1
            part += abs(b[j])
        total += abs(x) * part
    return total


def orbit(q, v, h, p):
    """Build the nominal polynomial and bound its full-step defect."""
    H = 1 << p
    Q = [[x, h * u >> 40] for x, u in zip(q, v)]
    D = [[[], []] for _ in pairs]
    Z = [[] for _ in pairs]
    G = [[] for _ in pairs]
    hh = h * h
    quiet = 0
    for n in range(1500):
        w = [0] * 6
        peak = 0
        for t, (i, j) in enumerate(pairs):
            z, g = Z[t], G[t]
            r = 0
            for b, d in enumerate(D[t]):
                d.append(Q[2 * j + b][n] - Q[2 * i + b][n])
                peak = max(peak, abs(d[n]))
                r += 2 * sum(map(int.__mul__, d[: (n + 1) // 2], reversed(d)))
                if not n % 2:
                    r += d[n // 2] ** 2
            z.append(r >> p)
            if not n:
                need(z[0] > 0)
                g.append(math.isqrt((1 << (5 * p)) // z[0] ** 3))
            else:
                g.append(
                    -sum((2 * n + k) * z[k] * g[n - k] for k in range(1, n + 1))
                    // (2 * n * z[0])
                )
            peak = max(peak, abs(z[n]), abs(g[n]))
            for b, d in enumerate(D[t]):
                f = (sum(map(int.__mul__, d, reversed(g))) * hh >> (p + 80)) // (
                    (n + 1) * (n + 2)
                )
                w[2 * i + b] += m[j] * f
                w[2 * j + b] -= m[i] * f
        for x, y in zip(Q, w):
            x.append(y)
        quiet = (
            quiet + 1
            if peak < (1 + max(g[0] // z[0] for g, z in zip(G, Z))) << 13
            else 0
        )
        if quiet >= 4:
            break
    N = n + 1
    need(N >= 6)
    delta = 1
    dmin = 128 * H
    for t, (i, j) in enumerate(pairs):
        sq = mag = 0
        for b, d in enumerate(D[t]):
            d.extend(Q[2 * j + b][k] - Q[2 * i + b][k] for k in (N, N + 1))
            rad = l1(d[1:])
            sq += max(0, abs(d[0]) - rad) ** 2
            mag += abs(d[0]) + rad
            delta += up(tail(d, d, N) + tail(d, G[t], N), H)
        delta += up(tail(Z[t], G[t], N), H)
        need(mag < 120 * H)
        dmin = min(dmin, math.isqrt(sq))
    base = delta * (N + 2) ** 2
    need(H < dmin * 16384 and base << 125 < H)
    return (
        [sum(x) for x in Q],
        [sum(i * a for i, a in enumerate(x)) * B // h for x in Q],
        D,
        G,
        dmin,
        base,
        N,
    )


# Polynomials at scale S, with an absolute error on [0,1].
K = 18
S = 1 << 80


def short(a, p):
    return [x >> (p - 80) for x in a[:K]] + [0] * max(0, K - len(a)), K + up(
        l1(a[K:]), 1 << (p - 80)
    )


def poly_mul(A, B):
    a, e = A
    b, f = B
    return (
        [sum(map(int.__mul__, a, b[i::-1])) >> 80 for i in range(K)],
        K + up(tail(a, b, K) + e * (l1(b) + f) + f * l1(a), S),
    )


def plus(A, B, k=1):
    return [x + k * y for x, y in zip(A[0], B[0])], A[1] + abs(k) * B[1]


def jac(D, G, h, p, dmin, base):
    """Approximate the scaled acceleration Jacobian with certified remainder."""
    J = np.zeros((K, 6, 6), dtype=object)
    loss = 0
    H = 1 << p
    for (i, j), (dx, dy), g in zip(pairs, D, G):
        x, y = short(dx, p), short(dy, p)
        xx, yy, xy = poly_mul(x, x), poly_mul(y, y), poly_mul(x, y)
        z = plus(xx, yy)
        gs, ge = short(g, p)
        gh = (
            [u * h * h >> 80 for u in gs],
            K + up((ge + up((base << 77) * S, H)) * h * h, S),
        )
        need(z[0][0] > 0)
        for a, b, r in [(0, 0, xx), (1, 1, yy), (0, 1, xy)]:
            num = poly_mul(plus(z if a == b else ([0] * K, 0), r, -3), gh)
            c = []
            for n in range(K):
                c.append(
                    (num[0][n] * S - sum(map(int.__mul__, c, z[0][n:0:-1]))) // z[0][0]
                )
            err = plus(num, poly_mul((c, 0), z), -1)
            loss = max(loss, up((l1(err[0]) + err[1]) * H * H, dmin * dmin))
            col = np.array(c, dtype=object)
            for u, v in [(a, b)] if a == b else [(a, b), (b, a)]:
                for left, right in ((i, j), (j, i)):
                    J[:, 2 * left + u, 2 * right + v] += m[right] * col
                    J[:, 2 * left + u, 2 * left + v] -= m[right] * col
    return J, 36 * loss


def norm(A):
    return int(abs(A).sum(axis=1).max())


def transport(A, V, J, loss, h):
    # A and V are the linear dependence on at most 36 fixed unit-box coordinates.
    R = [A, V * h // B]
    for k in range(K):
        u = J[: k + 1].transpose(1, 0, 2).reshape(6, -1) @ np.concatenate(R[k::-1])
        R.append(u // (S * (k + 1) * (k + 2)))
    nor = list(map(norm, R))
    bound = (
        up(2 * (tail(nor, list(map(norm, J)), K) + loss * sum(nor)), S)
        + 72 * (K + 2) ** 3
    )
    return sum(R), sum(i * a for i, a in enumerate(R)) * B // h, bound


def start(e, f):
    M = np.eye(12, dtype=object)
    return e * M[:6], f * M[6:]


def main():
    p, block, limit = 735, 21, 4000
    need(type(np.eye(1, dtype=object)[0, 0]) is int)
    t0 = time.process_time()
    print(
        "Step, time, precision, order, log2 position and velocity error bounds, log2 Jacobian error bound, CPU seconds"
    )
    tick = 0
    q = [x << p for x in (1, 3, -2, -1, 1, -1)]
    v = [0] * 6
    e = f = 0
    A, V = start(1 << 130, 1 << 130)
    for step in range(1, limit + 1):
        H = 1 << p
        r = min(
            math.hypot(*[(q[2 * i + b] - q[2 * j + b]) / H for b in (0, 1)])
            for i, j in pairs
        )
        h = int(B * 0.13 * math.sqrt(r**3 / 12))
        need(0 < h < B)
        q, v, D, G, d, base, N = orbit(q, v, h, p)
        J, loss = jac(D, G, h, p, d, base)
        a = 2 * norm(A)
        b = 2 * norm(V)
        A, V, defect = transport(A, V, J, loss, h)
        # Uniform position error via the full Lipschitz bound.
        x = h * h * 36 * 1000000 * H**3
        y = B * B * 970299 * d**3
        need(x < y)
        eps = base << 92
        tube = up(2 * ((a + e + eps) * B + h * (b + f)) * y, B * (2 * y - x))
        need(tube * 200 < d)
        # Second-order force remainder.
        nonlin = up(500 * h * h * tube * tube * H**3, B * B * d**4)
        rhs = eps + defect + nonlin
        e = up(2 * ((e + rhs) * B + h * f) * y, B * (2 * y - x))
        f += up((rhs * y + x * e) * B, h * y) + 74
        tick += h
        if step % block == 0 or tick >= 62 * B or step == limit:
            te = e + 2 * norm(A)
            tf = f + 2 * norm(V)
            print(
                step,
                round(tick / B, 5),
                p,
                N,
                te.bit_length() - p,
                tf.bit_length() - p,
                loss.bit_length() - 80,
                round(time.process_time() - t0, 2),
                flush=True,
            )
            if tick >= 62 * B:
                e, f = te, tf
                break
            # Convert the oldest twelve directions to an error box.
            if A.shape[1] >= 36:
                e += 2 * norm(A[:, :12])
                f += 2 * norm(V[:, :12])
                A = A[:, 12:]
                V = V[:, 12:]
            shift = min(te.bit_length(), tf.bit_length()) - 158
            if shift > 0:
                p -= shift
                need(p > 154)
                q = [x >> shift for x in q]
                v = [x >> shift for x in v]
                A = A // (1 << shift)
                V = V // (1 << shift)
                e = (e >> shift) + 52
                f = (f >> shift) + 52
            # Use fresh independent variables for the residual box.
            a, vv = start(e, f)
            A = np.concatenate((A, a), axis=1)
            V = np.concatenate((V, vv), axis=1)
            e = f = 0
    need(tick >= 62 * B)
    out = "\n".join(
        f"body {i // 2 + 1} axis {i % 2} q={x} v={y}"
        for i, (x, y) in enumerate(zip(q, v))
    )
    out += f"\ntick={tick} P={p} E={e} F={f}"
    print(out)
    verify(out)
    print('{"interval":["1","1"]}')


# Terminal test with exact rational interval arithmetic.
def add(a, b):
    return a[0] + b[0], a[1] + b[1]


def mul(a, b):
    values = [i * j for i in a for j in b]
    return min(values), max(values)


def scale(k, a):
    return mul((k, k), a)


def dot(a, b):
    return add(mul(a[0], b[0]), mul(a[1], b[1]))


def verify(text):
    rows = re.findall(r"^body (\d) axis (\d) q=(-?\d+) v=(-?\d+)$", text, re.M)
    if len(rows) != 6:
        raise ValueError("need a complete terminal enclosure")
    meta = re.findall(r"^tick=(\d+) P=(\d+) E=(\d+) F=(\d+)$", text, re.M)
    ((tick, P, E, V),) = [tuple(map(int, m)) for m in meta]
    H = 2**P
    q, v = {}, {}
    for row in rows:
        i, j, x, y = map(int, row)
        q[i, j] = F(x - E, H), F(x + E, H)
        v[i, j] = F(y - V, H), F(y + V, H)

    def combine(src, weights):
        out = []
        for j in (0, 1):
            t = (F(0), F(0))
            for i, k in enumerate(weights, 1):
                t = add(t, scale(k, src[i, j]))
            out.append(t)
        return out

    outer, inner = (1, F(-4, 9), F(-5, 9)), (0, -1, 1)
    X = combine(q, outer)
    U = combine(v, outer)
    Y = combine(q, inner)
    W = combine(v, inner)
    R2, r2, dotprod = dot(X, X), dot(Y, Y), dot(X, U)
    J = add(mul(Y[0], W[1]), scale(-1, mul(Y[1], W[0])))
    if not (
        tick >= 62 * 2**40
        and R2[0] > 64
        and 0 < r2[0] <= r2[1] < 4
        and dotprod[0] > 0
        and dotprod[0] ** 2 > F(169, 25) * R2[1]
        and J[1] < F(-3, 10)
    ):
        raise ArithmeticError("terminal box fails test")
    if not (
        F(169, 25) - F(24, 6) > F(9, 4)
        and F(9, 8) * F(9, 4) - 10 - F(27, 6) > F(-769, 60)
        and F(12, 6**2) / F(3, 2) < F(3, 10)
    ):
        raise ArithmeticError("escape inequalities failed")
    # Conserved quantities must lie in the terminal intervals.
    from math import isqrt

    mass = (3, 4, 5)

    def contains(a, value):
        if not a[0] <= value <= a[1]:
            raise ArithmeticError("conservation law failed")

    for x in combine(q, mass) + combine(v, mass):
        contains(x, 0)
    angular = energy = (F(0), F(0))
    for i, mi in enumerate(mass, 1):
        cv = [v[i, 0], v[i, 1]]
        energy = add(energy, scale(F(mi, 2), dot(cv, cv)))
        angular = add(
            angular,
            scale(mi, add(mul(q[i, 0], v[i, 1]), scale(-1, mul(q[i, 1], v[i, 0])))),
        )
        for j in range(1, i):
            delta = [add(q[i, k], scale(-1, q[j, k])) for k in range(2)]
            lo, hi = dot(delta, delta)
            if lo <= 0:
                raise ArithmeticError("distance interval contains zero")
            S = 10**80
            # A downward and an upward enclosure for the reciprocal distance.
            inv = (F(isqrt(S * S // hi), S), F(1 + isqrt(S * S // lo), S))
            energy = add(energy, scale(-mi * mass[j - 1], inv))
    contains(angular, 0)
    contains(energy, F(-769, 60))
    print("Center of mass, momentum, angular momentum and energy checks passed.")
    print("Terminal comparisons passed at T =", F(tick, 2**40))
    for name, pair in [("R^2", R2), ("r^2", r2), ("X dot U", dotprod), ("J", J)]:
        lo, hi = pair
        print(name, "[", lo * 10**8 // 1, ",", -((-hi * 10**8) // 1), "] / 10^8")


if __name__ == "__main__":
    main()
