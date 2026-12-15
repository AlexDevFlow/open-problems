"""Optional certificate search. Print JSON on stdout for separate exact checking."""

from fractions import Fraction
import json

from scipy.optimize import linprog

from check import PAIR_ROWS, PLANES, coefficients, constraints


def generate():
    rows = constraints()
    # Minimize the extra pair multipliers at a fixed right-hand side.
    costs = [int(name in PAIR_ROWS) for name in rows]
    columns = list(zip(*rows.values()))
    matrix = [[-x for x in col] for col in columns[:-1]]
    for m, coeffs in coefficients():
        if not any(coeffs):
            continue
        result = linprog(
            costs,
            A_ub=matrix,
            b_ub=[-x for x in coeffs],
            A_eq=[columns[-1]],
            b_eq=[sum(coeffs[i] for i in PLANES)],
            bounds=(0, None),
            method="highs",
        )
        if not result.success:
            raise ArithmeticError(f"Search failed at {m}")
        ratios = [Fraction(float(t)).limit_denominator(10000) for t in result.x]
        yield m, {key: str(x) for key, x in zip(rows, ratios) if x}


if __name__ == "__main__":
    print(json.dumps(dict(generate()), indent=2))
