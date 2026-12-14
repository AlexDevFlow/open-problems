"""Emit a finite proof graph. Lean checks every leaf and every relabeling."""
from pathlib import Path
from verify import matrix, positive

ROOT = Path(__file__).resolve().parent
weights = [tuple(map(int, row.split())) for row in (ROOT / 'weights.txt').read_text().splitlines()]


def order(parents):
    # Stable ties preserve the original order of isomorphic subtrees.
    n = len(parents)
    kids = [[] for _ in range(n + 1)]
    for i, p in enumerate(parents, 1):
        kids[p].append(i)
    keys = [None] * (n + 1)
    for i in reversed(range(n + 1)):
        kids[i].sort(key=lambda j: keys[j], reverse=True)
        keys[i] = (1 + sum(keys[j][0] for j in kids[i]), tuple(keys[j][1] for j in kids[i]))
    q = [0]
    for i in q:
        q.extend(kids[i])
    return tuple(q.index(parents[j-1]) for j in q[1:]), [j-1 for j in q[1:]]


def packed(a, base=10):
    return sum(x * base**i for i, x in enumerate(a))


def render():
    levels = [{()}]
    for _ in range(9):
        levels.append({order(p + (k,))[0] for p in levels[-1] for k in range(len(p)+1)})
    assert list(map(len, levels)) == [1,1,2,4,9,20,48,115,286,719]
    names = {p: f't{i}' for i, p in enumerate(p for lev in reversed(levels) for p in sorted(lev))}
    yield 'namespace SimplexNine\nset_option maxHeartbeats 0\nset_option maxRecDepth 8192'
    for p in names:
        n, d = len(p), packed(p)
        yield f'theorem {names[p]} : Blocks (decode {n} {d}) :='
        if n == 9:
            w = next(w for w in weights if positive(matrix(p, w)))
            yield f'  leaf {d} {packed(w,100)} (by decide +kernel)'
        else:
            yield '  grow _ (by decide) ('
            for k in range(n+1):
                q, f = order(p + (k,))
                g = [f.index(j) for j in range(len(f))]
                yield f'    each (step {k} {packed(f)} {packed(g)} {names[q]} (by decide +kernel)) ('
            yield '    empty' + ')'*(n+2)
    yield 'theorem impossible : Blocks (decode 0 0) := ' + names[()]
    yield 'end SimplexNine'


if __name__ == '__main__':
    (ROOT / 'Cases.lean').write_text('import Trees\n' + '\n'.join(render()) + '\n')
