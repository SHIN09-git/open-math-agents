"""Verify the point and grid inequalities in red_bound.md with standard Python 3."""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb, factorial, prod

from double_hits import PAIRS, VERTICES, realizations

WEIGHTS = ((-4, -17, 34), (-17, -5, 10), (34, 10, 66))
CLASSES = {1: 0, 2: 0, 3: 1, 4: 1, 6: 2}


def orders(values):
    """Ways to assign these degrees, or these classes, to labeled positions."""
    return factorial(len(values)) // prod(factorial(n) for n in Counter(values).values())


def points():
    generated = kept = labeled = retained = tight = 0
    margins = {}
    for d in combinations_with_replacement((0, 1, 2, 3, 4, 6), 7):
        if sum(d) % 2:
            continue
        e = sum(d) // 2
        m = comb(e, 2) - sum(comb(i, 2) for i in d)
        phi = sum(min(2, i)*(12-2*i) for i in d) - 4*m
        r = d.count(6)
        gamma = comb(r, 2) if e != 11 else 0
        base = 3289 - 329*e - 16*phi + 44*d.count(2) - 88*gamma - 34*r
        multiplicity = orders(d)
        for edges in realizations(d):
            generated += 1
            labeled += multiplicity
            adj = [set() for i in VERTICES]
            w = 0
            for i, j in edges:
                adj[i].add(j)
                adj[j].add(i)
                w += WEIGHTS[CLASSES[d[i]]][CLASSES[d[j]]]
            missing = [(i, j) for i, j in PAIRS if (i, j) not in edges]
            if any(d[i] == d[j] == 4 and len(adj[i] | adj[j]) < 5 for i, j in missing):
                continue
            kept += 1
            retained += multiplicity
            c = sum(len(adj[i] & adj[j]) >= 2 for i, j in missing)
            margin = base - 22*c + w
            if margin < 0:
                raise ValueError(("point", d, edges, margin))
            margins[e] = min(margins.get(e, margin), margin)
            if margin == 0:
                tight += multiplicity
    print("Fixed degree order:", generated, "retained:", kept)
    print("No degree five:", labeled, "retained:", retained, "tight:", tight)
    print("Minimum point margins:", *(margins.get(e, -1) for e in range(22)))
    if (labeled, retained, tight) != (1142968, 1106813, 3150):
        raise ValueError("labeled graph counts")


def grids():
    def data(side):
        x, y, r = (side.count(i) for i in range(3))
        return x*(8*r+2*y), r if r >= 2 else 0, r

    def multiplicity(side):
        return orders(side)*2**(3-side.count(2))

    checked = tight = labeled = equal = 0
    triples = combinations_with_replacement(range(3), 3)
    for rows, cols in combinations_with_replacement(triples, 2):
        a, c, r = data(rows)
        b, d, s = data(cols)
        loss = 2*r*s*(4-(r-1)*(s-1))
        w = sum(WEIGHTS[i][j] for i, j in product(rows, cols))
        margin = 5*(a+b) + 11*loss + 102*(c+d) - w
        if margin < 0:
            raise ValueError(("grid", rows, cols, margin))
        size = multiplicity(rows)*multiplicity(cols)*(1 if rows == cols else 2)
        checked += 1
        labeled += size
        if margin == 0:
            tight += 1
            equal += size
    print("Unordered class patterns:", checked, "tight:", tight)
    print("Ordered grids:", labeled, "tight:", equal)
    if (checked, tight, labeled, equal) != (55, 3, 15625, 400):
        raise ValueError("grid counts")


if __name__ == "__main__":
    points()
    grids()
    if 11*3289 // 329 != 109:
        raise ArithmeticError("final bound")
    print("At most 109 grids, allowing red lines.")
