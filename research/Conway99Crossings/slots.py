"""Count the seven-vertex graphs in slots.md, with no grid tables or solver."""

from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import factorial, prod
import sys

from double_hits import PAIRS, realizations


def score(adj, edges, d):
    # A repeated neighbourhood only costs its multiplicity beyond the first.
    open_pairs = [tuple(sorted(adj[i])) for i in range(7) if d[i] == 2
                  and tuple(sorted(adj[i])) not in edges]
    s = len(open_pairs)-len(set(open_pairs))
    c = a = 0
    for i, j in PAIRS:
        if (i, j) in edges:
            continue
        common = adj[i] & adj[j]
        if len(common) > 3:
            return None
        if len(common) >= 2:
            c += 1
            a += any(edge in edges for edge in combinations(sorted(common), 2))
    return 3*d.count(1) + 2*(c+s) + a


def check():
    hist = Counter()
    fixed = 0
    for d in combinations_with_replacement(range(5), 7):
        if sum(d) % 2:
            continue
        e = sum(d)//2
        limit = 3*e*e-56*e+276
        size = factorial(7)//prod(factorial(n) for n in Counter(d).values())
        for edges in realizations(d):
            adj = [set() for _ in d]
            for i, j in edges:
                adj[i].add(j)
                adj[j].add(i)
            value = score(adj, edges, d)
            if value is None:
                continue
            if value > limit:
                raise ValueError((d, edges, value, limit))
            fixed += 1
            hist[e, value] += size
    return fixed, hist


def main():
    fixed, hist = check()
    if sys.argv[1:] == ["--hist"]:
        for e, v in sorted(hist):
            print(e, v, hist[e, v])
        return
    if len(sys.argv) != 1:
        raise SystemExit("usage: slots.py [--hist]")
    print("Fixed degree order:", fixed)
    print("Labelled graphs:", sum(hist.values()))
    print("edges maximum limit tight")
    for e in range(15):
        bound = 3*e*e-56*e+276
        print(e, max(v for f, v in hist if f == e), bound, hist[e, bound])
    if not 29*9*104 < 99*276 < 29*9*105:
        raise ValueError("final inequality")
    print("Grid upper bound without red lines:", (99*276)//(29*9))


if __name__ == "__main__":
    main()
