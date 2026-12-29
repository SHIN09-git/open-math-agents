"""The nine exceptional degree sequences in double_hits.md. Standard Python 3."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb

VERTICES = range(7)
PAIRS = list(combinations(VERTICES, 2))


def realizations(residual, i=0):
    """For this fixed degree order, choose forward neighbours one row at a time."""
    if i == 7:
        yield frozenset()
        return
    available = [j for j in range(i + 1, 7) if residual[j]]
    for neighbours in combinations(available, residual[i]):
        rest = list(residual)
        rest[i] = 0
        for j in neighbours:
            rest[j] -= 1
        for edges in realizations(rest, i + 1):
            yield edges.union((i, j) for j in neighbours)


def exceptional():
    for d in combinations_with_replacement(range(5), 7):
        if sum(d) % 2:
            continue
        e = sum(d) // 2
        k = 2*(e-9)*(e-10) + 4 + 4*d.count(0) + d.count(1) + d.count(3)
        high = 7 - d.count(0) - d.count(1)
        bound = min(sum(comb(j, 2) for j in d) // 2, comb(high, 2) - e + d.count(1))
        if k <= bound:
            yield e, d, k


def check():
    result = []
    for e, d, k in sorted(exceptional()):
        before, kept, tight = 0, 0, 0
        histogram = Counter()
        for edges in realizations(d):
            before += 1
            adj = [{j for j in VERTICES if tuple(sorted((i, j))) in edges}
                   for i in VERTICES]
            missing = [(i, j) for i, j in PAIRS if (i, j) not in edges]
            if any(d[i] == d[j] == 4 and len(adj[i] | adj[j]) < 5 for i, j in missing):
                continue
            kept += 1
            c = sum(len(adj[i] & adj[j]) >= 2 for i, j in missing)
            histogram[c] += 1
            if c > k:
                raise ValueError((d, edges, c, k))
            if c == k:
                tight += 1
                if min(d) < 2 or e not in (9, 10):
                    raise ValueError("equality profile")
                if e == 9 and not any(d[i] == d[j] == 2 for i, j in edges):
                    raise ValueError("missing 22 edge")
        result.append((e, "".join(map(str, d)), k, before, kept, max(histogram), tight))
    return result


if __name__ == "__main__":
    rows = check()
    print("e  degrees  k  generated  kept  max_c  tight")
    for row in rows:
        print(*row)
    if len(rows) != 9 or 212*99 != 22*9*106 or not 9*2*(10+1-2-2) < 6*3*8:
        raise ValueError("final check")
    print("No red lines implies at most 105 grids.")
