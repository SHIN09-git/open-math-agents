"""Check grid107.md with integer arithmetic and the Python standard library."""
from collections import Counter
from itertools import combinations_with_replacement as multisets, product
from math import comb, factorial, prod
from pathlib import Path

from double_hits import PAIRS, realizations

DEGREES = (1, 2, 3, 4, 6)


def load_weights():
    rows = Path(__file__).with_suffix(".txt").read_text(encoding="utf-8-sig").splitlines()
    weights = {}
    for line in rows:
        i, j, *values = map(int, line.split())
        if len(values) != 11 or (i, j) in weights:
            raise ValueError(line)
        weights[i, j] = values
    if set(weights) != set(multisets(DEGREES, 2)):
        raise ValueError("weight keys")
    return weights


def orders(seq):
    return factorial(len(seq)) // prod(factorial(n) for n in Counter(seq).values())


def u(d):
    return 12 - 2*d


def points(weights):
    kept = tests = tight = 0
    maxima = {}
    for d in multisets((0,) + DEGREES, 7):
        if sum(d) % 2:
            continue
        e = sum(d) // 2
        m = comb(e, 2) - sum(comb(i, 2) for i in d)
        phi = sum(min(2, i)*u(i) for i in d) - 4*m
        r, n2, size = d.count(6), d.count(2), orders(d)
        for edges in realizations(d):
            adj = [set() for i in d]
            w = 0
            for i, j in edges:
                adj[i].add(j)
                adj[j].add(i)
                k = e + 1 - d[i] - d[j]
                if not 0 <= k <= 10:
                    raise ValueError("crossing count")
                w += weights[d[i], d[j]][k]
            missing = [(i, j) for i, j in PAIRS if (i, j) not in edges]
            if any(d[i] == d[j] == 4 and len(adj[i] | adj[j]) != 5 for i, j in missing):
                continue
            kept += 1
            tests += size
            c = sum(len(adj[i] & adj[j]) >= 2 for i, j in missing)
            small = 22*e + phi - 2*n2 + c
            maxima[r] = max(maxima.get(r, small), small)
            score = 100*e + 4*phi - 12*n2 + 6*c + 10*r - w
            if small > 212 + 15*r or score > 981:
                raise ValueError((d, edges, small, score))
            if score == 981:
                tight += size
    print("Fixed orders retained:", kept, "labeled:", tests, "tight at 981:", tight)
    print("Maximum small-case scores by red count:", dict(sorted(maxima.items())))
    return tests, tight


def column(rows, cols, j, weights):
    """At fixed row-direction counts, maximize each column-direction count."""
    choices = []
    for i in rows:
        lx = sum(h <= 2 for h in rows) - (i <= 2)
        ly = sum(h <= 2 for h in cols) - (j <= 2)
        w = weights[tuple(sorted((i, j)))]
        xmax = 0 if rows.count(6) > (i == 6) else 10
        ymax = 0 if cols.count(6) > (j == 6) else 10
        choices.append([max(w[x+y] + lx*x + ly*y for y in range(min(10-x, ymax)+1))
                        for x in range(xmax+1)])
    return max(choices[0][a] + choices[1][b] + choices[2][c]
               for a, b, c in product(*(range(len(v)) for v in choices))
               if b+c <= u(rows[0]) and a+c <= u(rows[1]) and a+b <= u(rows[2]))


def bound(rows, cols, weights):
    return sum(cols.count(j)*column(rows, cols, j, weights) for j in set(cols))


def grids(weights):
    normal = special = tight = total = equal = 0
    for rows, cols in multisets(multisets(DEGREES, 3), 2):
        size = orders(rows)*orders(cols)*(1 if rows == cols else 2)
        total += size
        if min(rows.count(6), cols.count(6)) >= 2:
            special += 1
            continue
        normal += 1
        red = sum(side.count(6) for side in (rows, cols) if side.count(6) >= 2)
        rhs = 30*red + 3*sum(u(i) for i in rows+cols if i <= 2)
        lhs = min(bound(rows, cols, weights), bound(cols, rows, weights))
        if lhs > rhs:
            raise ValueError((rows, cols, lhs, rhs))
        if lhs == rhs:
            tight += 1
            equal += size
    print("Ordinary patterns:", normal, "special:", special, "tight:", tight)
    print("Ordered patterns:", total, "tight in the ordinary case:", equal)
    if (normal, special, total) != (615, 15, 15625):
        raise ValueError("grid counts")
    return total, equal


if __name__ == "__main__":
    table = load_weights()
    if points(table) != (1106813, 7875) or grids(table) != (15625, 102):
        raise ValueError("labeled counts")
    if (99*212+45*6)//(22*9) != 107 or 11*981//100 != 107:
        raise ArithmeticError("final sums")
    print("At most 107 grids, with red lines allowed.")
