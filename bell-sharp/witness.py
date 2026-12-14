"""Explicit Bell behavior and local models for one-setting deletions.

Only integers are needed. The quantum component uses units of 1/20.
Bob's settings are tuples. For X >= 3, -1 denotes a free coordinate.
For X = 2, (0,0) denotes the special setting. All b >= 2 have zero mass.
"""
from collections import defaultdict
from itertools import product
from fractions import Fraction


def change(f, j, a):
    return f[:j] + (a,) + f[j+1:]


class Witness:
    def __init__(self, X, A, B=2):
        if min(X, A, B) < 2:
            raise ValueError('X, A, B must be at least two')
        self.X, self.A, self.B = X, A, B
        self.F = list(product(range(A), repeat=X))
        self.base = 640
        self.den = self.base * len(self.F) + 20
        self.zero = (0,) * X
        self.special = self.zero
        self.lines = []
        if X == 2:
            self.Y = [self.special] + list(product(range(1, A), repeat=2))
        else:
            self.lines = [change(change(self.zero, (i-1) % X, 1), i, -1) for i in range(X)]
            covered = {change(line, i, a) for i, line in enumerate(self.lines) for a in range(A)}
            self.Y = self.lines + [f for f in self.F if f not in covered]
        self.K = A**X-X*(A-1)
        if len(set(self.Y)) != self.K:
            raise ArithmeticError('incorrect number of settings')

    def ell(self, y, f):
        if self.X > 2:
            return sum(c >= 0 and c != a for c, a in zip(y, f)) - 1
        if y == self.special:
            return int(f[0] != 0) + int(f[1] != 0) - 1
        return int(f[1] == y[1]) - int(f[0] == y[0])

    def effect(self, y):
        """Return (u,z,x) such that N_1 = (u I + z Z + x X)/10."""
        if self.X == 2:
            if y == self.special:
                return (5, 3, 4)
            if y == (1, 1):
                return (5, -3, 4)
            if y[0] == 1:
                return (10, 0, 0)
        else:
            if y == self.zero:
                return (5, 3, 4)
            if y == self.lines[2]:
                return (5, 3, -4)
            if y == self.lines[1]:
                return (10, 0, 0)
        return (0, 0, 0)

    @staticmethod
    def alice(j, a):
        if j >= 2:
            return 20 * (a == 0)
        return 10 * (a in (0, 1))

    def joint1(self, y, j, a):
        u, z, x = self.effect(y)
        if j >= 2:
            return 2*u*(a == 0)
        return u+(z, x)[j]*(1-2*a) if a < 2 else 0

    def baseline(self, y, f):
        e = self.ell(y, f)
        return self.base if e < 0 else self.base//2 if e == 0 else 0

    def signed(self, omit):
        """Signed distribution over Alice's strings, in units of 1/20."""
        if omit not in self.Y:
            raise ValueError('invalid deletion')
        w = defaultdict(int)
        if self.X == 2:
            w[0, 0], w[1, 1], w[0, 1], w[1, 0] = 3, 3, 7, 7
            if omit != self.special:
                i, j = omit
                w[i, j] += 4
                w[i, 0] -= 4
                w[0, j] -= 4
                w[0, 0] += 4
        else:
            mass = defaultdict(int, {self.zero: 7, self.lines[2]: 7, self.lines[1]: 10})
            mass[omit] -= 4
            for y, m in mass.items():
                w[tuple(max(c, 0) for c in y)] += m
            initial = dict(w)
            for i, line in enumerate(self.lines):
                for a in range(1, self.A):
                    deficit = self.alice(i, a)-sum(m for f, m in initial.items() if f[i] == a)
                    w[change(line, i, a)] += deficit
                    w[change(line, i, 0)] -= deficit
        return {f: m for f, m in w.items() if m}

    def signed1(self, y, w):
        """Signed masses for Bob's answer 1, for a retained setting."""
        t = defaultdict(int, {f: m for f, m in w.items() if self.ell(y, f) < 0})
        forced = dict(t)
        def res(i, a):
            return self.joint1(y, i, a) - sum(m for f, m in forced.items() if f[i] == a)
        if self.X > 2:
            anchor = tuple(max(c, 0) for c in y)
            ties = [change(anchor, j, a) for j, c in enumerate(y) if c >= 0
                    for a in range(self.A) if a != c]
            for f in ties:
                j = next(i for i, c in enumerate(y) if c >= 0 and f[i] != c)
                t[f] += self.joint1(y, j, f[j])
            if -1 in y:
                i = y.index(-1)
                for a in range(1, self.A):
                    t[change(ties[0], i, a)] += res(i, a)
                    t[ties[0]] -= res(i, a)
        elif y == self.special:
            for a in range(1, self.A):
                t[a, 0] += res(0, a)
                t[0, a] += res(1, a)
        else:
            i, j = y
            t[i, j] += res(0, i)
            for a in range(1, self.A):
                if a != i:
                    t[a, 0] += res(0, a)
                if a != j:
                    t[0, a] += res(1, a)
            t[0, 0] += 2*self.effect(y)[0] - sum(t.values())
        return {f: m for f, m in t.items() if m}

    def local_model(self, omit):
        """Yield Alice string, probability, conditional Bob probabilities of 1.

        Given the string, use independent coins for all retained settings.
        This specifies the joint weight on every pair of deterministic functions.
        """
        w = self.signed(omit)
        ts = {y: self.signed1(y, w) for y in self.Y if y != omit}
        for f in self.F:
            mass = self.base + w.get(f, 0)
            yield f, Fraction(mass, self.den), {
                y: Fraction(self.baseline(y, f)+t.get(f, 0), mass) for y, t in ts.items()
            }
