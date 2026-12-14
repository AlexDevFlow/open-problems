"""Check the ten-normal obstruction using only Python 3 and integer arithmetic."""
from functools import lru_cache
from itertools import product
from pathlib import Path


@lru_cache(None)
def size(tree):
    return 1 + sum(map(size, tree))


def canonical(parents):
    # A vertex is represented by the sorted tuple of its child subtrees.
    children = [[] for _ in range(10)]
    for i in range(9, 0, -1):
        tree = tuple(sorted(children[i], key=lambda t: (size(t), t), reverse=True))
        children[parents[i - 1]].append(tree)
    return tuple(sorted(children[0], key=lambda t: (size(t), t), reverse=True))


def breadth_first(tree):
    queue = [tree]
    parents = []
    for i, children in enumerate(queue):
        parents.extend([i] * len(children))
        queue.extend(children)
    return tuple(parents)


def matrix(parents, weights):
    # x_0 = -sum(x_1,...,x_9). Form the symmetric matrix of
    # 2 sum_i w_i x_i (x_i - x_parent(i)) in those nine variables.
    m = [[0] * 9 for _ in range(9)]
    for i, (p, w) in enumerate(zip(parents, weights)):
        m[i][i] += 2 * w
        if p == 0:
            for j in range(9):
                m[i][j] += w
                m[j][i] += w
        else:
            m[i][p - 1] -= w
            m[p - 1][i] -= w
    return m


def positive(m):
    # Each next matrix is the Schur complement times the positive pivot.
    # No rounding or division is involved.
    while m:
        row = m[0]
        if row[0] <= 0:
            return False
        m = [[row[0] * a - r[0] * b for a, b in zip(r[1:], row[1:])]
             for r in m[1:]]
    return True


def main():
    lines = Path(__file__).with_name('weights.txt').read_text().splitlines()
    weights = [tuple(map(int, line.split())) for line in lines]
    if not all(len(w) == 9 and min(w) > 0 for w in weights):
        raise ValueError('Each certificate needs nine positive weights')
    seen = set()
    count = 0
    for p in product(*(range(i) for i in range(1, 10))):
        count += 1
        tree = canonical(p)
        if tree in seen:
            continue
        q = breadth_first(tree)
        if len(q) != 9 or canonical(q) != tree:
            raise ValueError('Invalid relabeling', p, q)
        if not any(positive(matrix(q, w)) for w in weights):
            raise ValueError('Missing certificate', q)
        seen.add(tree)
    if (count, len(seen)) != (362880, 719):
        raise ValueError('Unexpected enumeration size', count, len(seen))
    print(f'PASS: {count} parent assignments, {len(seen)} rooted trees, '
          f'{len(weights)} available weight vectors.')


if __name__ == '__main__':
    main()
