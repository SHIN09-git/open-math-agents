"""Integer verification of the point inequality in grid103.md (Python 3.9+)."""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial, prod
from pathlib import Path
import sys

from double_hits import PAIRS, VERTICES, realizations

# Work in units of 1/2, including the correction for interchanging the tips.
PSI = (0, 0, 44, 40, 24, 0, 0)
LIMIT = 2*4831


def graph(edges):
    adj = [set() for _ in VERTICES]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    common = {(i, j): tuple(sorted(adj[i] & adj[j])) for i, j in PAIRS}
    if max(map(len, adj)) > 4 or max(map(len, common.values())) > 3:
        return None
    arrows = [(f, v) for f in PAIRS if f not in edges
              for v in combinations(common[f], 2)]
    return adj, common, arrows


@cache
def diagonal(caps, delta, incoming, outgoing):
    """Maximize the correction on two corners, with one outgoing choice."""
    best = 0
    for x in product(*(range(u+1) for u in caps)):
        total, b = sum(x), x.count(2)
        extra = sum(n*z for n, z in zip(x, delta))
        # With no arrows into this corner, take any compatible target.
        if total <= 3:
            out = max((z for i, j, z in outgoing if x[i] == x[j] == 0), default=0)
            best = max(best, out+2*(extra-(b > 0)*PSI[total]))
        # An incoming arrow and an outgoing one must share an index.
        # This branch has no outgoing arrow on the diagonal.
        for r in product(*(range(min(x[i], x[j])+1) for i, j, z in incoming)):
            a = sum(r)
            if a == 0 or not max(x) <= total-a <= 3:
                continue
            used = [0]*len(x)
            price = 0
            for n, (i, j, z) in zip(r, incoming):
                used[i] += n
                used[j] += n
                price += n*z
            if all(u <= n for u, n in zip(used, x)):
                sign = (a > b) - (a < b)
                best = max(best, 2*(extra+sign*PSI[total]-price))
    return best


def check_point(edges, data, m, pi):
    """Return twice the left hand side of the local inequality."""
    adj, common, arrows = data
    d = tuple(map(len, adj))
    if len(m) != 7 or set(pi) != set(arrows) or any(z < 0 for z in pi.values()):
        raise ValueError("bad price dimensions or sign")
    for i, t in enumerate(d):
        low = any(d[j] == 1 for j in adj[i])
        if (t <= 1 and m[i] != 0 or t == 2 and m[i] != 52
                or t >= 3 and m[i] < 52+8*low):
            raise ValueError(("bad single price", i, m[i]))
    e = len(edges)
    clean = [(i, j) for i, j in edges if min(d[i], d[j]) >= 2]
    pairs = sum(set(f).isdisjoint(g) for f, g in combinations(clean, 2))
    result = 2*(511*e+4*pairs) + sum((12-2*t)*z for t, z in zip(d, m))
    for i, j in edges:
        a, b = sorted((d[i], d[j]))
        k = e+1-a-b
        result -= 2*((52+8*(a == 1))*k - 300*((a == 1)+(b == 1))
                     - 32*((a, b) == (1, 2)))
    for v, c in common.items():
        if not c:
            continue
        leaves = sum(d[j] == 1 for j in v)
        caps = tuple(2 if d[i] == 2 else 1 for i in c)
        delta = tuple(100 + leaves*(4 if d[i] == 2 else 12) - m[i] for i in c)
        incoming = tuple((c.index(i), c.index(j), pi[(i, j), v])
                         for i, j in combinations(c, 2) if (i, j) not in edges)
        outgoing = () if v in edges else tuple(
            (c.index(i), c.index(j), pi[v, (i, j)]) for i, j in combinations(c, 2))
        result += 2*diagonal(caps, delta, incoming, outgoing)
    return result


def overrides():
    # A verified price assignment may be transported by a degree-preserving
    # relabelling. Store its value, not a separately guessed set of prices.
    values = {}
    path = Path(__file__).with_suffix(".txt")
    for line in path.read_text("ascii").splitlines():
        word, *fields = line.split()
        edges = frozenset((int(i), int(j)) for i, j in zip(word[::2], word[1::2]))
        if (not edges.issubset(PAIRS)
                or word != "".join(f"{i}{j}" for i, j in sorted(edges))):
            raise ValueError(word)
        data = graph(edges)
        if data is None or edges in values:
            raise ValueError(("invalid or repeated graph", word))
        d = tuple(map(len, data[0]))
        if d != tuple(sorted(d)) or len(fields) != 7+len(data[2]):
            raise ValueError(("bad order or length", word))
        prices = list(map(int, fields))
        value = check_point(edges, data, prices[:7], dict(zip(data[2], prices[7:])))
        if value > LIMIT:
            raise ValueError(("bad certificate", word, value))
        for perm in permutations(VERTICES):
            if all(d[i] == d[j] for i, j in enumerate(perm)):
                image = frozenset(tuple(sorted((perm[i], perm[j]))) for i, j in edges)
                values[image] = value
    return values


def verify():
    special = overrides()
    hist = Counter()
    fixed = 0
    for d in combinations_with_replacement(range(5), 7):
        if sum(d) % 2:
            continue
        weight = factorial(7)//prod(factorial(n) for n in Counter(d).values())
        for edges in realizations(d):
            data = graph(edges)
            if data is None:
                continue
            fixed += 1
            if edges in special:
                strategy, value = -1, special.pop(edges)
            else:
                m = [0 if t <= 1 else 52 if t == 2 else
                     100+12*min(2, sum(d[j] == 1 for j in data[0][i]))
                     for i, t in enumerate(d)]
                for strategy in (0, 12, 16, 20, 22):
                    pi = dict.fromkeys(data[2], 2*strategy)
                    value = check_point(edges, data, m, pi)
                    if value <= LIMIT:
                        break
                else:
                    raise ValueError(("uncovered graph", sorted(edges), value))
            hist[len(edges), strategy, LIMIT-value] += weight
    if special or fixed != 11133 or sum(hist.values()) != 1021888:
        raise ValueError("point counts")
    if 511*9*104-99*4831 != 27:
        raise ValueError("final gap")
    return fixed, hist


def main():
    if sys.argv[1:] not in ([], ["--hist"]):
        raise SystemExit("usage: grid103.py [--hist]")
    fixed, hist = verify()
    if len(sys.argv) == 2:
        for key in sorted(hist):
            print(*key, hist[key])
        return
    print("Fixed degree order:", fixed)
    print("Labelled graphs:", sum(hist.values()))
    print("Tight:", sum(n for (e, j, s), n in hist.items() if not s))
    print("Histogram rows:", len(hist))
    print("Grid upper bound without red lines:", (99*4831)//(9*511))


if __name__ == "__main__":
    main()
