"""Recount the twelve-edge example independently, with explicit sets."""
from collections import Counter
from math import comb

EDGES = [(0,1),(0,2),(0,3),(0,4),(1,5),(2,5),(1,6),(2,6),
         (1,7),(2,7),(3,7),(4,7)]

def signature(mask):
    parts = [{i} for i in range(8)]
    for i, (u, v) in enumerate(EDGES):
        if mask >> i & 1:
            block = parts[u] | parts[v]
            for a in block:
                parts[a] = block
    rank = 8 - len(set(map(frozenset, parts)))
    return rank, int(4 in parts[3]), int(6 in parts[5])

full = (1 << len(EDGES)) - 1
counts = Counter()
for m in range(full + 1):
    k, u, v = signature(m)
    j, x, y = signature(m ^ full)
    counts[k+j, (u-x)*(v-y)] += 1
raw = [(counts[h,1]-counts[h,-1])//2 for h in range(15)]
assert all(counts[h,1]-counts[h,-1] == 2*raw[h] for h in range(15))
assert raw == [0]*7+[1,10,31,22,-20,16,0,0]
shifted = [sum(comb(h,j)*raw[h] for h in range(j,15)) for j in range(15)]
assert min(shifted) >= 0
print("Witness, signed counts at rank sum 11", counts[11,1], counts[11,-1])
print("Half-sum in x", raw)
print("Half-sum in x-1", shifted)
