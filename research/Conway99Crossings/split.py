"""Two integer inequalities in split.md. Uses only the Python standard library."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement as multisets, product
from math import comb, factorial, prod

COST = {"0": 0, "1": 1, "2": 2, "N": 0, "T": 0}
PRICE = {
    3: {"011": -4, "01T": 12, "02T": 24, "111": -1, "11T": 14,
        "122": 3, "12T": 24, "22N": 4, "22T": 12},
    4: {"01": 6, "02": 12, "12": 6, "1T": 12, "2T": 24},
    6: {},
}
BONUS = (0, 18, 24)


def price(d, marked, word):
    if d >= 3:
        return PRICE[d].get(word, 0)
    z, a = word.count("0"), word.count("1")
    if marked:
        return 6 * ((z == 1) + (z + a == 1))
    if "T" in word:
        if z:
            return 0
        if a:
            return 8
        return 16 if d == 1 else 12
    if z == 1:
        if a:
            return -4
        return -14 if d == 1 else -6
    return -2 if d == 1 and not z and a == 1 else 0


@lru_cache(None)
def matrices(k):
    rows = [r for r in product(range(3), repeat=k) if sum(r) == 2]
    return [a for a in product(rows, repeat=k) if all(sum(c) == 2 for c in zip(*a))]


@lru_cache(None)
def high_pair(x, y):
    # Keep the least cost for each set of doubled cells.
    best = {}
    for matrix in matrices(len(x)):
        full = {i: r.index(2) for i, r in enumerate(matrix) if 2 in r}
        if "T" in x and x.index("T") not in full:
            continue
        if "T" in y and y.index("T") not in full.values():
            continue
        value = f = 0
        for i, row in enumerate(matrix):
            for j, n in enumerate(row):
                a, b = x[i], y[j]
                if n == 1:
                    value += 3 * abs(COST[a] - COST[b])
                if n == 2:
                    value += 6 * (COST[a] + COST[b]) + 4 * ({a, b} == {"T", "N"})
                    f += a == b == "T"
        key = tuple(full.items()), f
        best[key] = min(value, best.get(key, value))
    return tuple((dict(edges), f, val) for (edges, f), val in best.items())


def high_bound(x, y, z):
    least = None
    for (a, i, u), (b, j, v), (c, h, w) in product(
            high_pair(x, y), high_pair(y, z), high_pair(z, x)):
        if any(c.get(b.get(t)) == s for s, t in a.items()):
            continue
        value = u + v + w + BONUS[i + j + h]
        least = value if least is None else min(least, value)
    if least is None:
        raise ValueError((x, y, z))
    return least


def transport(x, y):
    if len(x) != len(y):
        raise ValueError((x, y))
    return 6 * sum(abs(int(a) - int(b)) for a, b in zip(sorted(x), sorted(y)))


@lru_cache(None)
def low_pair(x, y):
    """Fix the doubled cells involving T, then relax all remaining cells."""
    u, v = x.replace("T", ""), y.replace("T", "")
    result = []
    if "T" in x and "T" in y:
        result.append((1, transport(u, v)))
    ordinary = []
    for a in (set(u) if "T" in y else {""}):
        for b in (set(v) if "T" in x else {""}):
            base = 6 * (int(a or "0") + int(b or "0"))
            ordinary.append(base + transport(u.replace(a, "", 1), v.replace(b, "", 1)))
    if ordinary:
        result.append((0, min(ordinary)))
    return tuple(result)


def low_bound(x, y, z):
    return min(u + v + w + BONUS[i + j + h]
               for (i, u), (j, v), (h, w) in product(
                   low_pair(x, y), low_pair(y, z), low_pair(z, x))
               if i + j + h < 3)


@lru_cache(None)
def marked_pair(x, y):
    result = 0
    for level in ("0", "1"):
        a = sum(s <= level for s in x)
        b = sum(s <= level for s in y)
        result += 6 * max(abs(a - b), int(a == b == 1))
    return result


def line_hist(d, marked=False):
    alphabet = "012" if marked else "012T"
    words = ["".join(q) for q in multisets(alphabet, 6 - d) if q.count("T") <= 1]
    if d == 3:
        words.append("22N")
    hist = Counter()
    for x, y, z in multisets(words, 3):
        if marked:
            bound = marked_pair(x, y) + marked_pair(y, z) + marked_pair(z, x)
        elif d < 3:
            bound = low_bound(x, y, z)
        else:
            bound = high_bound(x, y, z)
        hist[bound - sum(price(d, marked, w) for w in (x, y, z))] += 1
    return hist


def point_graphs(deg):
    """Label the vertices in degree order and choose the higher neighbours."""
    edges = [set() for _ in deg]

    def visit(i):
        if i == len(deg):
            yield edges
            return
        want = deg[i] - len(edges[i])
        free = [j for j in range(i + 1, len(deg)) if len(edges[j]) < deg[j]]
        for later in combinations(free, want):
            if any(a in edges[b] and a in edges[c] and b in edges[c]
                   for a, b, c in combinations(edges[i], 3)):
                return
            for j in later:
                edges[i].add(j)
                edges[j].add(i)
            yield from visit(i + 1)
            for j in later:
                edges[j].remove(i)
                edges[i].remove(j)

    yield from visit(0)


def point_hist():
    hist = [Counter() for _ in range(8)]
    ordered = 0
    for ds in multisets((0, 1, 2, 3, 4, 6), 7):
        if sum(ds) % 2 or ds.count(6) > 1:
            continue
        low = [i for i, d in enumerate(ds) if d <= 2]
        if not low:
            continue
        choices = [-1] + (low if 6 not in ds and len(low) >= 2 else [])
        m = comb(sum(ds) // 2, 2) - sum(comb(d, 2) for d in ds)
        lift = factorial(7) // prod(factorial(n) for n in Counter(ds).values())
        for edges in point_graphs(ds):
            for t in choices:
                rare = ds == (0, 3, 3, 3, 3, 3, 3)
                label = ["T" if i == t else "N" if rare and not d else str(min(d, 2))
                         for i, d in enumerate(ds)]
                total = 0
                for i, d in enumerate(ds):
                    word = "".join(sorted(label[j] for j in range(7)
                                          if i != j and j not in edges[i]))
                    total += price(d, i == t, word)
                b = len(low) - (t >= 0)
                value = sum(COST[s] * (12 - 2 * d) for s, d in zip(label, ds)) - 4 * m
                gap = total - 6 * value - 14 * (t >= 0) - 16 * rare - 8 + 130 * (b - 1)
                hist[b][gap] += lift
                ordered += 1
    return hist, ordered


def show(name, hist):
    if not hist or min(hist) < 0:
        raise ValueError((name, min(hist, default=None)))
    print(name, sum(hist.values()), min(hist), hist[min(hist)], sum(i * n for i, n in hist.items()))
    for i in sorted(hist):
        print(" ", i, hist[i])


if __name__ == "__main__":
    for degree in (3, 4, 0, 1, 2):
        show(f"J{degree}", line_hist(degree))
    for degree in range(3):
        show(f"T{degree}", line_hist(degree, True))
    distribution, count = point_hist()
    print("degree-ordered", count)
    for index in range(1, 8):
        show(f"B{index}", distribution[index])
