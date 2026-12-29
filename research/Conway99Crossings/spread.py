"""Integer checks for spread.md, using only Python's standard library."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb

# Each state specifies the reserved slot and whether a T slot must be present.
STATES = (("B", False), ("N", False), ("B", True), ("N", True), ("X", True))
PRICE = {3: (-10, -11, 20, 12, 14), 4: (0, 0, 0, -2, -12), 6: (0,) * 5}
END = {"o": 16, "B": 0, "N": -8, "X": -6, "T": 0}


def edge_value(i, j):
    extra = 14 if i == j == "T" else 7 if {i, j} == {"N", "T"} else 0
    return END[i] + END[j] + extra


@lru_cache(None)
def between(left, right):
    """All partial matchings respecting the mandatory slots on both sides."""
    k = len(left)
    ans = []
    for size in range(k + 1):
        if size == k - 1:
            continue
        for src in combinations(range(k), size):
            if "T" in left and left.index("T") not in src:
                continue
            for dst in permutations(range(k), size):
                if "T" in right and right.index("T") not in dst:
                    continue
                pairs = dict(zip(src, dst))
                ans.append((pairs, sum(edge_value(left[i], right[j]) for i, j in pairs.items())))
    return ans


def branches(d):
    k = 6 - d
    words = [(x + "T" * t).ljust(k, "o") for x, t in STATES]
    hist = Counter()
    for states in product(range(5), repeat=3):
        target = sum(PRICE[d][i] for i in states)
        x, y, z = (words[i] for i in states)
        for (a, ab), (b, bc), (c, ca) in product(between(x, y), between(y, z), between(z, x)):
            if any(c.get(b.get(j)) == i for i, j in a.items()):
                continue
            hist[ab + bc + ca - target] += 1
    return hist


def points(ell, t):
    hist = Counter()
    has = t >= 0
    kind = "B" if ell else ("X" if t == 0 else "N")
    for high in combinations_with_replacement((3, 4, 6), 6 - has):
        deg = high + (ell,) + ((t,) if has else ())
        if sum(deg) % 2 or high.count(6) + has > 1 or high.count(6) > ell:
            continue
        m = comb(sum(deg) // 2, 2) - sum(comb(i, 2) for i in deg)
        v8 = (12 * ell - 8) * (12 - 2 * ell) + 16 * sum(12 - 2 * d for d in high) - 32 * m
        base = v8 + 14 * has - 20 * (has and (ell == 0 or t == 0))
        base += 28 * (kind == "N") + 16 * (kind == "X")
        for low_edge in range(1 + int(ell > 0 and t > 0)):
            for near in combinations(range(len(high)), max(t, 0) - low_edge):
                price = sum(PRICE[d][STATES.index((kind, has and i not in near))]
                            for i, d in enumerate(high))
                hist[price - base] += 1
    return hist


def show(name, hist, floor):
    if not hist or min(hist) < floor:
        raise ValueError((name, hist))
    print(name, sum(hist.values()), min(hist), hist[min(hist)], sum(v * n for v, n in hist.items()))
    for gap in sorted(hist):
        print(" ", gap, hist[gap])


if __name__ == "__main__":
    for d in (3, 4):
        show(f"J{d}", branches(d), 0)
    for ell in range(3):
        for t in (-1, 0, 1, 2):
            show(f"L{ell}T{t}", points(ell, t), 2)
