"""Check the two inequalities of grid105.md using only Python's standard library."""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement as multisets, product
from math import comb, factorial, prod
from pathlib import Path
import sys

from double_hits import PAIRS, realizations

DEGREES = (1, 2, 3, 4, 6)


def weights():
    w = {}
    for row in Path(__file__).with_suffix(".txt").read_text("ascii").splitlines():
        i, j, *v = map(int, row.split())
        if len(v) != 11 or (i, j) in w:
            raise ValueError(row)
        w[i, j] = tuple(v)
    if set(w) != set(multisets(DEGREES, 2)):
        raise ValueError("cell keys")
    return w


def orders(seq):
    return factorial(len(seq)) // prod(factorial(n) for n in Counter(seq).values())


def u(d):
    return 12 - 2*d


def check_points(w):
    fixed = 0
    slacks = Counter()
    best = {}
    for d in multisets((0,) + DEGREES, 7):
        if sum(d) % 2:
            continue
        e = sum(d) // 2
        r = d.count(6)
        m = comb(e, 2) - sum(comb(i, 2) for i in d)
        phi = sum(min(2, i)*u(i) for i in d) - 4*m
        size = orders(d)
        for edges in realizations(d):
            adj = [set() for _ in d]
            for i, j in edges:
                adj[i].add(j)
                adj[j].add(i)
            missing = [(i, j) for i, j in PAIRS if (i, j) not in edges]
            if any(d[i] == d[j] == 4 and len(adj[i] | adj[j]) != 5 for i, j in missing):
                continue
            c = sum(len(adj[i] & adj[j]) >= 2 for i, j in missing)
            total = 0
            for i, j in edges:
                k = e + 1 - d[i] - d[j]
                if not 0 <= k <= 10:
                    raise ValueError("crossings")
                total += w[d[i], d[j]][k]
            lhs = 40*e + 2*phi - 4*d.count(2) + 2*c - 2*r*(e-2) - total
            if lhs > 385:
                raise ValueError(("point", d, edges, lhs))
            best[r] = max(best.get(r, lhs), lhs)
            fixed += 1
            slacks[385-lhs] += size
    print("Point graphs / labeled / tight:", fixed, sum(slacks.values()), slacks[0])
    print("Point maxima by red count:", dict(sorted(best.items())))
    if fixed != 11657 or sum(slacks.values()) != 1106813:
        raise ValueError("point tally")
    return slacks


def z(i):
    return 2 if i == 1 else int(i == 2)


def budget(side):
    """Right side for one parallel triple, moving the eight-fold correction over."""
    red = side.count(6)
    amount = sum(3*z(i)*u(i) for i in side)
    if red == 1:
        amount -= 8*(14-sum(side))
    if red == 2 and min(side) in (3, 4):
        amount += 12*u(min(side))
    if red == 3:
        amount += 8*24
    return amount


def check_grids(w):
    @cache
    def column(rows, cols, j):
        """At this column keep all three row-direction counts, maximize the rest."""
        choices = []
        for i in rows:
            other_rows, other_cols = list(rows), list(cols)
            other_rows.remove(i)
            other_cols.remove(j)
            missed_red = other_rows.count(6) + other_cols.count(6)
            hit_rows = sum(map(z, other_rows))
            hit_cols = sum(map(z, other_cols))
            xmax = 0 if 6 in other_rows else 10
            ymax = 0 if 6 in other_cols else 10
            vals = w[tuple(sorted((i, j)))]
            choices.append([
                max(vals[x+y] + 2*(i+j+x+y-10)*missed_red + x*hit_rows + y*hit_cols
                    for y in range(min(10-x, ymax)+1)) for x in range(xmax+1)
            ])
        return max(choices[0][a] + choices[1][b] + choices[2][c]
                   for a, b, c in product(*(range(len(t)) for t in choices))
                   if b+c <= u(rows[0]) and a+c <= u(rows[1]) and a+b <= u(rows[2]))

    def upper(rows, cols):
        return sum(column(rows, cols, j) for j in cols)

    patterns, slacks = Counter(), Counter()
    for rows, cols in multisets(multisets(DEGREES, 3), 2):
        cap = budget(rows) + budget(cols)
        bound = min(upper(rows, cols), upper(cols, rows))
        if bound > cap:
            raise ValueError(("grid", rows, cols, bound, cap))
        patterns[cap-bound] += 1
        slacks[cap-bound] += orders(rows)*orders(cols)*(1 if rows == cols else 2)
    print("Grid patterns / labeled / tight / labeled tight:",
          sum(patterns.values()), sum(slacks.values()), patterns[0], slacks[0])
    if sum(patterns.values()) != 630 or sum(slacks.values()) != 15625:
        raise ValueError("grid tally")
    return slacks


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--slacks"]):
        raise SystemExit("usage: python3 -B grid105.py [--slacks]")
    table = weights()
    points, grids = check_points(table), check_grids(table)
    if points[0] != 50883 or grids[0] != 304:
        raise ValueError("tight counts")
    if sys.argv[1:]:
        for tag, hist in (("P", points), ("G", grids)):
            for slack, n in sorted(hist.items()):
                print(tag, slack, n)
    if 360*106 - 99*385 != 45:
        raise ArithmeticError("final sum")
    print("The local checks for at most 105 grids pass, allowing red lines.")
