"""Verify the two small inequalities in grid_bound.md. Assume d_T <= 4."""

from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb


def weight(i, j, e):
    i, j = sorted((i, j))
    if (i, j) == (1, 2):
        return -60
    if i != 2:
        return 0
    if j == 2:
        return 44 if e <= 9 else 20 - 24 * (e - 10)
    if j == 3:
        return -8 if e <= 9 else -28 - 24 * (e - 10)
    return -20 * max(0, e - 10)


def profiles():
    """Count edges meeting degree-two vertices, allowing extra profiles."""
    for d in combinations_with_replacement(range(5), 7):
        if sum(d) % 2:
            continue
        n = Counter(d)
        a = n[2]
        others = (1, 3, 4)
        for cross in product(*(range(n[j] * min(a, j) + 1) for j in others)):
            twice = 2 * a - sum(cross)
            if twice % 2 or not 0 <= twice <= a * (a - 1):
                continue
            # Remove the vertices of degree two. Among the remaining positive
            # labels each internal edge of a class uses two stubs there.
            left = [i * n[i] - x for i, x in zip(others, cross)]
            r = 7 - a - n[0]
            if all(v <= (r - 1) * n[i] and 2 * v <= sum(left) + n[i] * (n[i] - 1)
                   for i, v in zip(others, left)):
                x, y, z = cross
                yield d, (x, twice // 2, y, z)


def point_test():
    hist, low = Counter(), {}
    for d, edges in profiles():
        e = sum(d) // 2
        m = comb(e, 2) - sum(comb(j, 2) for j in d)
        phi = sum(min(2, j) * (12 - 2*j) for j in d) - 4*m
        cost = sum(x * weight(2, i, e) for i, x in enumerate(edges, 1))
        slack = 4516 - 460*e + cost - 21*phi
        if slack < 0:
            raise ValueError((d, edges, slack))
        hist[e] += 1
        low[e] = min(low.get(e, slack), slack)
    print("Profiles by e:", [hist[e] for e in range(15)])
    print("Minimum margins:", [low[e] for e in range(15)])
    if sum(hist.values()) != 301:
        raise ValueError("profile count")


def side_loss(side):
    cap = sum(12 - 2*i for i in side)
    return sum(max(0, 3 * (12 - 2*i) - cap) for i in side if i <= 2)


def grid_test():
    triples = list(combinations_with_replacement(range(1, 5), 3))
    tally = Counter()
    for rows, cols in combinations_with_replacement(triples, 2):
        a = side_loss(rows) + side_loss(cols)
        d = rows + cols
        b = 30*d.count(1) + 24*d.count(2) - 198 + 6*sum(d)
        s = 0
        if rows == (2, 2, 2) and cols[:2] == (2, 2):
            s = 10 if cols[-1] == 4 else 12
        upper = sum(max(weight(i, j, e) + 2*s*(e-10) for e in range(15))
                    for i in rows for j in cols)
        slack = (21-s)*a + s*b - upper
        if slack < 0:
            raise ValueError((rows, cols, slack))
        tally[s] += 1
    print("Grid templates by multiplier:", dict(tally))
    if tally != {0: 207, 10: 1, 12: 2}:
        raise ValueError("template count")


if __name__ == "__main__":
    point_test()
    grid_test()
    if 11 * 4516 != 49676 or 460 * 108 - 49676 != 4:
        raise ValueError("rounding")
    print("Assuming every line is in at most four grids, g <= 107.")
