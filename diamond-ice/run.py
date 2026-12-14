"""Count short circuits and bound the diamond ice constant using rational arithmetic."""
from collections import defaultdict, Counter
from fractions import Fraction as F
import json


def half_trails(steps, first, vertices, edges):
    """Group edge-simple trails starting at zero by endpoint."""
    groups = defaultdict(list)

    def visit(x, length, seen_v, seen_e):
        if length == steps:
            groups[x].append((seen_v, seen_e))
            return
        sign = -1 if length % 2 else 1
        for direction in (range(4) if length else [first]):
            y = list(x)
            y[direction] += sign
            y = tuple(y)
            edge = (x if sign == 1 else y, direction)
            e = 1 << edges.setdefault(edge, len(edges))
            if seen_e & e:
                continue
            v = 1 << vertices.setdefault(y, len(vertices))
            visit(y, length + 1, seen_v | v, seen_e | e)

    visit((0, 0, 0, 0), 0, 1, 0)
    return groups


def circuits(length):
    """Density of unoriented circuits per vertex by number of distinct vertices."""
    vertices, edges = {(0, 0, 0, 0): 0}, {}
    left = half_trails(length // 2, 0, vertices, edges)
    right = half_trails(length // 2, 1, vertices, edges)
    counts = Counter()
    for x, paths in left.items():
        others = right.get(x, ())
        for v, e in paths:
            for w, f in others:
                if not (e & f):
                    counts[(v | w).bit_count()] += 1
    return {k: F(12 * n, 2 * length) for k, n in sorted(counts.items())}


def lower_bound(table):
    # q counts total activity per vertex, with multiplicity of visits.
    q = sum(n * c / 3**k for n, row in table.items() for k, c in row.items())
    pressure = F(0)
    for n, row in table.items():
        for k, c in row.items():
            z = F(1, 3**k)
            m = z + n * q / 3
            pressure += c * z * (1 - m/2 + m**2/6 - m**3/24)
    if pressure <= 0:
        raise ArithmeticError("expected a positive pressure correction")
    return F(3, 2) * (1 + pressure + pressure**2/2 + pressure**3/6 + pressure**4/24)


def rotate(site):
    """Advance the layer by one in the twice doubled strip."""
    u, v, p, q = site
    return (3 - v, u, q, p)


def adjacent(site):
    u, v, p, q = site
    yield (u - 1, v, p, q) if u else (u, v, 1 - p, q)
    yield (u + 1, v, p, q) if u < 3 else (u, v, 1 - p, q)
    yield (u, v - 1, p, q) if v else (u, v, p, 1 - q)
    yield (u, v + 1, p, q) if v < 3 else (u, v, p, 1 - q)


def local_matrix(group):
    """Sum the ice constraints on one connected component at height zero."""
    import numpy as np
    from itertools import product
    incoming, internal, outgoing = [], [], []
    for i in sorted(group):
        for j in adjacent(i):
            edge = tuple(sorted((i, j)))
            if j in group:
                if i < j:
                    internal.append(edge)
            elif i[1] != j[1]:
                incoming.append(edge)
            else:
                outgoing.append(edge)
    matrix = np.zeros((2**len(incoming), 2**len(outgoing)), dtype=np.int64)
    edges = incoming + internal + outgoing
    for bits in product((0, 1), repeat=len(edges)):
        selected = [edge for edge, on in zip(edges, bits) if on]
        if all(sum(i in edge for edge in selected) == 2 for i in group):
            code = int(''.join(map(str, bits)), 2)
            row = code >> (len(internal) + len(outgoing))
            col = code % 2**len(outgoing)
            matrix[row, col] += 1
    return incoming, outgoing, matrix


def program():
    from itertools import product
    remaining = set(product((0, 2), (0, 2), range(2), range(2)))
    groups = []
    while remaining:
        group = {min(remaining)}
        while True:
            bigger = group | {j for i in group for j in adjacent(i) if j in remaining}
            if bigger == group:
                break
            group = bigger
        remaining -= group
        groups.append(local_matrix(group))

    # Process groups with more inputs than outputs first to minimize memory.
    groups.sort(key=lambda g: len(g[1]) - len(g[0]))
    start = sorted(e for inputs, _, _ in groups for e in inputs)
    order = start
    ops = []
    for inputs, outputs, matrix in groups:
        rest = [e for e in order if e not in inputs]
        perm = [order.index(e) for e in rest + inputs]
        ops.append((perm, matrix))
        order = rest + outputs
    last = [order.index(tuple(sorted(map(rotate, e)))) for e in start]
    if sorted(last) != list(range(24)) or len(order) != 24:
        raise ArithmeticError("incorrect layer boundary")
    return ops, last


def advance(x, ops, last):
    for perm, matrix in ops:
        if int(x.max()) * int(matrix.sum(axis=0).max()) >= 2**63:
            raise OverflowError("unsafe contraction")
        rows = x.reshape((2,) * len(perm)).transpose(perm).reshape(-1, len(matrix))
        x = rows @ matrix
    return x.reshape((2,) * len(last)).transpose(last).reshape(-1)


def upper_bound():
    import numpy as np
    ops, last = program()
    x = np.full(2**24, 2**44, dtype=np.int64)
    for _ in range(18):
        y = advance(x, ops, last)
        if int(y.max()) + 1023 >= 2**63:
            raise OverflowError("unsafe scaling")
        x = (y + 1023) >> 10
    y = advance(x, ops, last)
    if int(x.max()) * 896 >= 2**63:
        raise OverflowError("unsafe comparison")
    if not np.all(y <= x * 832 + (x * 895) // 10000):
        raise ArithmeticError("transfer inequality failed")
    upper = F("1.52233639")
    if F(8320895, 10000) > upper**16:
        raise ArithmeticError("invalid root bound")
    return upper


def enclosure():
    table = {n: circuits(n) for n in range(6, 27, 2)}
    lower = F("1.50651803")
    if lower_bound(table) <= lower:
        raise ArithmeticError("lower certificate failed")
    return lower, upper_bound()


if __name__ == "__main__":
    print(json.dumps({"interval": list(map(str, enclosure()))}))
