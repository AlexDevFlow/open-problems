"""Verify every coefficient of the seven-vector overlap bound over the rationals."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from pathlib import Path


LABELS = range(7)
FOURS = list(combinations(LABELS, 4))
PLANES = [i for i, (a, b, c, d) in enumerate(FOURS) if a ^ b ^ c ^ d == 0]
# The only two rows beyond the published geometric constraints.
PAIR_ROWS = {"P01", "P02"}
EXPECTED = {
    "1277": {"P01": 1},
    "1367": {"P01": 1, "P02": 1},
    "1377": {"P01": 1, "P02": 1},
    "2277": {"P01": 1},
    "2377": {"P01": 1},
}


def constraints():
    """Each entry is the 35 coefficients of a row followed by its upper bound."""
    rows = {}
    for i, j, k in combinations(LABELS, 3):
        rows[f"T{i}{j}{k}"] = [int({i, j, k}.issubset(a)) for a in FOURS] + [1]
    for i, j in combinations(LABELS, 2):
        rows[f"O{i}{j}"] = [int(i not in a and j not in a) for a in FOURS] + [1]
    for i, j in permutations(LABELS, 2):
        rows[f"B{i}{j}"] = [int(i in a and j not in a) for a in FOURS] + [2]
    for j in (1, 2):
        rows[f"P0{j}"] = [int(0 in a and j in a) for a in FOURS] + [2]
    return rows


def coefficients():
    """Expand each product of four sums directly, combining equal monomials."""
    polys = []
    for four in FOURS:
        choices = [range(i + 1, 8) for i in four]
        polys.append(Counter(tuple(sorted(m)) for m in product(*choices)))
    for m in combinations_with_replacement(range(1, 8), 4):
        yield "".join(map(str, m)), [poly[m] for poly in polys]


def unique_keys(items):
    result = dict(items)
    if len(result) != len(items):
        raise ValueError("Repeated key in certificate")
    return result


def verify():
    rows = constraints()
    if len(PLANES) != 7 or len(rows) != 100:
        raise ArithmeticError("Unexpected problem size")
    # The ordered coordinate plane vector is feasible even for the two extra rows.
    # A separate abstract example shows that those two rows need justification.
    example = [Fraction(int(0 in a and 1 in a), 4) for a in FOURS]
    violations = set()
    for name, row in rows.items():
        if sum(row[i] for i in PLANES) > row[-1]:
            raise ArithmeticError(f"Plane vector violates {name}")
        if sum(x * y for x, y in zip(example, row)) > row[-1]:
            violations.add(name)
    if violations != {"P01"}:
        raise ArithmeticError("Unexpected behaviour of the abstract example")

    path = Path(__file__).with_name("dual.json")
    data = json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=unique_keys)
    extra = {}
    tests = zero = 0
    for m, target in coefficients():
        tests += 1
        if not any(target):
            zero += 1
            continue
        combination = [Fraction(0)] * 36
        for name, ratio in data.pop(m).items():
            if not isinstance(ratio, str):
                raise TypeError("Expected an exact rational string")
            amount = Fraction(ratio)
            if amount <= 0:
                raise ValueError(f"Nonpositive certificate multiplier at {m}, {name}")
            if name in PAIR_ROWS:
                extra.setdefault(m, {})[name] = amount
            for i, coeff in enumerate(rows[name]):
                combination[i] += amount * coeff
        if any(combination[i] < w for i, w in enumerate(target)):
            raise ArithmeticError(f"Insufficient coefficient at {m}")
        if combination[-1] != sum(target[i] for i in PLANES):
            raise ArithmeticError(f"Incorrect upper bound at {m}")
    if data or tests != 210 or zero != 45 or extra != EXPECTED:
        raise ArithmeticError("Unexpected certificate coverage or pair-row usage")
    print(f"{tests} coefficients verified, including {zero} identically zero.")
    print(f"{tests-len(extra)} use no pair assumption. Five use it: {', '.join(extra)}.")
    print("The abstract example satisfies the 98 published rows and violates P01.")


if __name__ == "__main__":
    verify()
