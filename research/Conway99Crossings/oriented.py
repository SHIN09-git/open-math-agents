"""Two local exclusions using signed products of corner rows. See oriented.md."""

from collections import Counter
from itertools import combinations

from deficits import assignments, complements, verify_shapes
from moments import verify_products
from redfree import census, red_free_rule
from resolution import verify_resolutions
from separation import check
from verify import ensure

PAIRS = tuple(combinations(range(7), 2))
SHAPES = (
    ((1, 0), (1, 4), (2, 4), (2, 8), (4, 0), (4, 4), (4, 4)),
    ((0, 4), (1, 0), (2, 4), (2, 8), (3, 6), (4, 0), (4, 4)),
)

# A key lists the directed nongrid pairs in order of their underlying pairs.
# (i, j, c) contributes c (r_i - 7 [x in X_i]) r_j. Indices start at zero.
CERTIFICATES = {
    "10 20 30 50 60 21 31 14 51 32 62 34": (
        (0, 10, -3), (2, 2, 1), (2, 8, -1), (4, 0, 3), (5, 2, -1),
        (5, 3, -1), (7, 2, -1), (7, 10, 4), (8, 3, -1), (9, 0, 3),
        (10, 0, -3), (10, 4, 1), (10, 5, -1), (11, 9, 3),
    ),
    "10 20 30 50 60 12 31 51 61 32 24 34": (
        (2, 2, 1), (3, 3, -1), (5, 2, -2), (8, 4, 1), (11, 1, -1),
    ),
    "01 20 30 40 05 60 21 31 41 61 32 42 35": (
        (0, 9, -3), (0, 10, 6), (2, 0, -10), (2, 2, -2), (2, 9, -2),
        (3, 3, 1), (4, 11, 6), (5, 11, 2), (7, 7, 4), (8, 4, -4),
        (8, 8, -1), (8, 11, 2), (9, 4, -6), (9, 11, -2), (10, 0, 6),
        (10, 9, 2), (11, 0, -6), (11, 5, 2), (11, 6, 4), (11, 10, -1),
        (12, 10, 7), (12, 12, -4),
    ),
}


def label(arcs):
    return " ".join(f"{a}{b}" for a, b in sorted(arcs, key=sorted))


def rows(arcs, group):
    """All rows for a single corner, ignoring the other three corners."""
    stars = [set(k for k, arc in enumerate(arcs) if arc[side] == v)
             for side in (0, 1) for v in range(7)]
    own = next((k for k, arc in enumerate(arcs) if sorted(arc) == list(group)), None)

    def choices(j):
        if j == own:
            return (1,)
        if set(group).isdisjoint(arcs[j]):
            return range(-3, 2)
        if own is not None and any(a == b for a, b in zip(arcs[own], arcs[j])):
            return (-1, 0)
        return (0,)

    # The order only affects speed. Enforce each star sum at its last entry.
    order = sorted(range(len(arcs)), key=lambda h: len(choices(h)))
    final = [[] for _ in order]
    for star in stars:
        if star:
            final[max(order.index(h) for h in star)].append(star)
    row = [0] * len(arcs)

    def visit(k):
        if k == len(order):
            yield tuple(row)
            return
        j = order[k]
        for value in choices(j):
            row[j] = value
            if all(sum(row[h] for h in star) == 0 for star in final[k]):
                yield from visit(k + 1)

    yield from visit(0)


def inequality(key, terms):
    arcs = tuple(tuple(map(int, token)) for token in key.split())
    ensure(label(arcs) == key and len(set(map(frozenset, arcs))) == len(arcs), "arc list")
    ensure(all(0 <= i < len(arcs) and 0 <= j < len(arcs) for i, j, _ in terms), "term index")
    total = count = 0
    minima = []
    for group in PAIRS:
        inside = [int(tuple(sorted(arc)) == group) for arc in arcs]
        scores = [sum(c * (r[i] - 7 * inside[i]) * r[j] for i, j, c in terms)
                  for r in rows(arcs, group)]
        ensure(scores, "empty row set")
        count += len(scores)
        minima.append(min(scores))
        total += min(scores)
    ensure(total > 0, f"nonpositive product bound for {key}")
    return count, minima


def exclusions():
    covered = Counter()
    for shape in SHAPES:
        d, a = zip(*shape)
        graphs = tables = 0
        for edges in complements(d):
            graphs += 1
            for t in assignments(edges, d, a):
                tables += 1
                ensure(all({t[i][j], t[j][i]} == {0, 2} for i, j in edges), "mixed pair")
                arcs = [(i, j) if t[i][j] else (j, i) for i, j in edges]
                key = label(arcs)
                if shape[5] == shape[6]:
                    swap = (0, 1, 2, 3, 4, 6, 5)
                    key = min(key, label((swap[i], swap[j]) for i, j in arcs))
                covered[key] += 1
        print("Shape", *[f"{i}{j}" for i, j in shape], "graphs", graphs, "tables", tables)
    ensure(covered.keys() == CERTIFICATES.keys(), "uncovered orientation")
    for key, terms in CERTIFICATES.items():
        count, minima = inequality(key, terms)
        print(key, "multiplicity", covered[key], "rows", count, "minima", *minima,
              "sum", sum(minima))
    return dict.fromkeys(SHAPES)


if __name__ == "__main__":
    print("Assume no line on six grids. Check clique/ and density/ separately.")
    verify_resolutions()
    verify_products()
    census()
    pattern = "oriented/bound_"
    rules = verify_shapes(pattern)
    extra = exclusions()
    ensure(rules.keys().isdisjoint(extra), "overlapping local tables")
    check(pattern, red_free_rule(rules | extra), 1296)
    print("If there is no red line, n >= 1296.")
