"""Count all cyclic eight-triple overlap equations exactly in Q(zeta_24)."""

from collections import Counter
from functools import lru_cache
from itertools import product


def reduce_poly(coefficients):
    """Polynomial remainder for z^8 - z^4 + 1 in ascending degree."""
    terms = list(coefficients)
    for i in range(len(terms) - 1, 7, -1):
        terms[i - 4] += terms[i]
        terms[i - 8] -= terms[i]
    return tuple((terms + [0] * 8)[:8])


@lru_cache(None)
def power(n):
    return reduce_poly([0] * (n % 24) + [1])


def linear(terms):
    total = [0] * 8
    for coefficient, exponent in terms:
        for i, t in enumerate(power(exponent)):
            total[i] += coefficient * t
    return tuple(total)


@lru_cache(None)
def multiply(left, right):
    terms = [0] * 15
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            terms[i + j] += x * y
    return reduce_poly(terms)


@lru_cache(None)
def conjugate(value):
    return linear((v, -i) for i, v in enumerate(value))


ZERO = (0,) * 8


def largest_count(a, b, c):
    """Compute a maximum over real t excluding 0 and 1, allowing t outside [0,1]."""
    fixed = 0
    ratios = {}
    for j, k in product(range(8), range(3)):
        # D*t = R, with z^3 of order eight and z^8 of order three.
        d = linear([(1, 3 * a * j), (-1, 0)])
        r = linear([(-1, 0), (-1, 3 * b * j + 8 * k), (-1, 3 * c * j - 8 * k)])
        if d == ZERO:
            fixed += int(r == ZERO)
            continue
        if r in (ZERO, d) or multiply(r, conjugate(d)) != multiply(d, conjugate(r)):
            continue
        for num, den in ratios:
            if multiply(num, d) == multiply(r, den):
                ratios[num, den] += 1
                break
        else:
            ratios[r, d] = 1
    return fixed + max(ratios.values(), default=0)


def verify():
    counts = Counter(largest_count(a, b, c)
                     for a, b, c in product(range(8), repeat=3) if a not in (0, 4))
    if counts != {2: 64, 3: 256, 4: 32, 6: 32}:
        raise ArithmeticError(counts)
    print(f"{sum(counts.values())} cyclic character triples checked.")
    for zeros, n in sorted(counts.items()):
        print(f"Maximum {zeros} zeros: {n} triples.")


if __name__ == "__main__":
    verify()
