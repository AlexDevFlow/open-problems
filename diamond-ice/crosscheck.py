"""Cross-check all circuit densities and selected rows of the transfer."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import random

import numpy as np
import run


def check_trails():
    table = {n: {} for n in range(6, 27, 2)}
    for line in Path(__file__).with_name("counts.txt").read_text().splitlines():
        n, k, rooted = map(int, line.split())
        table[n][k] = F(6 * rooted, n)
    for n, row in table.items():
        if run.circuits(n) != row:
            raise ArithmeticError(f"circuit counts differ at length {n}")
    lower = run.lower_bound(table)
    print("All circuit counts agree. Lower bound rounded down at 12 places:",
          (10**12 * lower) // 1, "/ 10^12")


def site(pair):
    i, j = pair
    return (min(i, 7-i), min(j, 7-j), int(i >= 4), int(j >= 4))


def check_columns():
    # Flatten the four replicas into an 8 by 8 torus. Assign the 8
    # same-height edges directly, with no transfer matrices.
    layer = set(product((0, 2, 5, 7), repeat=2))
    internal, incoming, outgoing = set(), [], []
    for i, j in sorted(layer):
        for di, dj in ((1, 0), (0, 1), (-1, 0), (0, -1)):
            nbr = ((i + di) % 8, (j + dj) % 8)
            if nbr in layer:
                internal.add(tuple(sorted(((i, j), nbr))))
            elif di:
                outgoing.append(((i, j), nbr))
            else:
                incoming.append(((i, j), nbr))
    if (len(internal), len(incoming), len(outgoing)) != (8, 24, 24):
        raise ArithmeticError("wrong edge counts")
    incoming.sort(key=lambda e: sorted(map(site, e)))
    # Inverse of the physical quarter-turn (i,j) -> (3-j,i) modulo 8.
    outgoing.sort(key=lambda e: sorted(site((j, (3-i) % 8)) for i, j in e))
    pins = {v: [1 << (23-k) for k, (p, _) in enumerate(incoming) if p == v]
            for v in layer}

    def column(index, x):
        fixed = {v: 0 for v in layer}
        for k, (v, _) in enumerate(outgoing):
            fixed[v] += (index >> (23-k)) & 1
        total = 0
        for bits in product(range(2), repeat=8):
            degree = fixed.copy()
            for (u, v), on in zip(internal, bits):
                degree[u] += on
                degree[v] += on
            base, choices = 0, []
            for v, masks in pins.items():
                need = 2 - degree[v]
                if not 0 <= need <= len(masks):
                    break
                if need == len(masks):
                    base |= sum(masks)
                elif need:
                    choices.append(masks)
            else:
                total += sum(int(x[base | sum(c)]) for c in product(*choices))
        return total

    rng = random.Random(305)
    x = np.random.default_rng(42).integers(1, 1000000, size=2**24, dtype=np.int64)
    y = run.advance(x, *run.program())
    indices = [0, 2**24 - 1] + rng.sample(range(2**24), 128)
    for index in indices:
        if int(y[index]) != column(index, x):
            raise ArithmeticError(f"transfer mismatch at {index}")
    print("Direct enumeration agrees on 130 columns of the transfer matrix.")


if __name__ == "__main__":
    check_columns()
    check_trails()
