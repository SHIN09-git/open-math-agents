"""Check grid104.md. Red lines are allowed. Only Python's standard library is needed."""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement as multisets, product
from math import comb, factorial, prod
from pathlib import Path
import sys

from double_hits import PAIRS, realizations

DEGREES = (1, 2, 3, 4, 6)


def weights():
    w = {}
    for line in Path(__file__).with_suffix(".txt").read_text("ascii").splitlines():
        i, j, *values = map(int, line.split())
        if len(values) != 11 or (i, j) in w:
            raise ValueError(line)
        w[i, j] = tuple(values)
    if set(w) != set(multisets(DEGREES, 2)):
        raise ValueError("weight keys")
    return w


def orders(d):
    return factorial(len(d)) // prod(factorial(n) for n in Counter(d).values())


def repetition_bound(adj, edges, missing):
    """Maximize the upper bound over possible targets of open repetitions."""
    targets = {}
    closed = set()
    for f in missing:
        i, j = f
        pairs = set(combinations(sorted(adj[i] & adj[j]), 2))
        if len(pairs) > 3:
            raise ValueError("four common neighbours on a nonedge")
        if pairs & edges:
            closed.add(f)
        elif pairs:
            targets[f] = pairs
    # Nonedges admitting an edge target are always charged at most 8 per
    # diagonal. Only the other sources need a nonedge target in the set.
    candidates = sorted(set().union(*targets.values()))
    if not all(g in targets or g in closed for g in candidates):
        raise ValueError("missing reverse pair")
    best = 0
    for size in range(len(candidates)+1):
        if 16*len(closed) + 14*len(targets) - 7*size <= best:
            break
        for group in combinations(candidates, size):
            small = set(group)
            score = 8*(2*len(closed) - len(small & closed))
            score += 7*sum(2 - (f in small) for f, opts in targets.items() if opts & small)
            best = max(best, score)
    return best


def check_points(w):
    fixed = 0
    hist, charges = Counter(), Counter()
    maxima = {}
    for d in multisets((0,) + DEGREES, 7):
        if sum(d) % 2:
            continue
        e = sum(d)//2
        m = comb(e, 2) - sum(comb(i, 2) for i in d)
        phi = sum(min(2, i)*(12-2*i) for i in d) - 4*m
        r = d.count(6)
        base = 265*e + 13*phi - 28*d.count(2) - 63*r*(e-7)
        size = orders(d)
        for edges in realizations(d):
            adj = [set() for _ in d]
            for i, j in edges:
                adj[i].add(j)
                adj[j].add(i)
            missing = [f for f in PAIRS if f not in edges]
            if any(d[i] == d[j] == 4 and len(adj[i] | adj[j]) < 5 for i, j in missing):
                continue
            closed = sum(len(a) == 2 and tuple(sorted(a)) in edges for a in adj)
            charge = repetition_bound(adj, edges, missing)
            total = sum(w[d[i], d[j]][e+1-d[i]-d[j]] for i, j in edges)
            slack = 2529 - (base - 4*closed + charge - total)
            maxima[r] = max(maxima.get(r, 2529-slack), 2529-slack)
            slack -= 118*comb(r, 2)
            if slack < 0:
                raise ValueError(("point", d, edges, slack))
            fixed += 1
            hist[slack] += size
            charges[charge] += size
    print("Point graphs / labeled / tight:", fixed, sum(hist.values()), hist[0])
    print("Point maxima before the intersection term:", dict(sorted(maxima.items())))
    if (fixed, sum(hist.values()), hist[0]) != (11657, 1106813, 11361):
        raise ValueError("point tally")
    return hist, charges


def check_grids(w):
    z = (0, 13, 5, 0, 0, 0, 0)

    @cache
    def column(rows, cols, j, price):
        other_cols = list(cols)
        other_cols.remove(j)
        ymax = min(12-2*b for b in other_cols)
        options = []
        for i in rows:
            left = sum(z[a] for a in rows) - z[i]
            right = sum(z[b] for b in cols) - z[j]
            if i == 2:
                right -= price*(cols.count(2) - (j == 2))
            v = w[tuple(sorted((i, j)))]
            missed = rows.count(6) - (i == 6) + other_cols.count(6)
            options.append([
                left*x + max(v[x+y] + right*y + 63*missed*(i+j+x+y-10)
                             for y in range(min(10-x, ymax)+1))
                for x in range(11)
            ])
        return max(options[0][a] + options[1][b] + options[2][c]
                   for a, b, c in product(range(11), repeat=3)
                   if b+c <= 12-2*rows[0] and a+c <= 12-2*rows[1] and a+b <= 12-2*rows[2])

    def by_columns(rows, cols, price):
        return (sum(column(rows, cols, j, price) for j in cols)
                + 8*price*rows.count(2)*cols.count(2))

    hist, patterns = Counter(), Counter()
    for rows, cols in multisets(multisets(DEGREES, 3), 2):
        price = 2 if rows == cols == (2, 2, 3) else 0
        paired = comb(rows.count(6), 2) + comb(cols.count(6), 2)
        cap = sum(3*z[i]*(12-2*i) for i in rows+cols) + 756*paired
        bound = min(by_columns(rows, cols, price), by_columns(cols, rows, price))
        if cap < bound:
            raise ValueError(("grid", rows, cols, cap, bound))
        if price:
            example = by_columns(rows, cols, 0), bound, cap
            print("223 / 223 before / after / cap:", *example)
            if example != (500, 472, 480):
                raise ValueError("223 example")
        hist[cap-bound] += orders(rows)*orders(cols)*(1 if rows == cols else 2)
        patterns[cap-bound] += 1
    print("Grid patterns / labeled / tight / labeled tight:",
          sum(patterns.values()), sum(hist.values()), patterns[0], hist[0])
    if (sum(patterns.values()), sum(hist.values()), patterns[0], hist[0]) != (630, 15625, 44, 383):
        raise ValueError("grid tally")
    return hist


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--slacks"]):
        raise SystemExit("usage: python3 -B grid104.py [--slacks]")
    w = weights()
    points, charges = check_points(w)
    grids = check_grids(w)
    if sys.argv[1:]:
        for tag, hist in (("B", charges), ("P", points), ("G", grids)):
            for value, n in sorted(hist.items()):
                print(tag, value, n)
    if (9*265, 3*63, 4*189, 2385*105 - 99*2529) != (2385, 189, 756, 54):
        raise ArithmeticError("final sum")
    print("The local checks for at most 104 grids pass, allowing red lines.")
