"""Odd line excess and an alternating square give n >= 1302. See odd.md."""

from collections import Counter

from deficits import assignments, complements, verify_shapes
from moments import verify_products
from oriented import exclusions, label
from redfree import census, red_free_rule
from resolution import verify_resolutions
from separation import check
from verify import BASE, ensure

SQUARE = ((0, 4), (2, 0), (2, 4), (2, 8), (4, 0), (4, 4), (4, 4))
MIXED = ((0, 2), (0, 4), (3, 2), (3, 2), (3, 6), (3, 6), (4, 4))


def classify(shape, swap, expected, graph_count):
    """Check that the hand argument covers every labelled assignment."""
    d, a = zip(*shape)
    u, v = swap
    ensure(shape[u] == shape[v], "unequal labels")
    permutation = list(range(7))
    permutation[u], permutation[v] = v, u
    counts = Counter()
    graphs = 0
    for edges in complements(d):
        graphs += 1
        for t in assignments(edges, d, a):
            arcs, mixed = [], []
            for i, j in edges:
                ensure(t[i][j] + t[j][i] == 2, "positive local excess")
                if t[i][j] == 1:
                    mixed.append((i, j))
                else:
                    arcs.append((i, j) if t[i][j] else (j, i))

            def key(p):
                return (label((p[i], p[j]) for i, j in arcs),
                        label(tuple(sorted((p[i], p[j]))) for i, j in mixed))

            counts[min(key(range(7)), key(permutation))] += 1
    ensure(graphs == graph_count and counts == {expected: 2}, "uncovered assignment", counts)
    print("Shape", *[f"{i}{j}" for i, j in shape], "graphs", graphs,
          "tables", sum(counts.values()), "arcs", expected[0], "mixed", expected[1] or "-")


def alternating_square():
    classify(SQUARE, (5, 6), ("01 20 30 04 50 60 21 31 51 32 62 34", ""), 6)
    # As proved in odd.md, the incoming sum at 1 forces v13 = -v01.
    # This completes the forbidden square 0-1-3-4-0.
    return {SQUARE: None}


def mixed_case():
    classify(MIXED, (4, 5), ("10 40 50 60 41 51 61 42 53", "02 03 12 13"), 3)


def opposite_pair(ng, t, k, i, j):
    """At k all pairs are directed, with exactly two out-arcs k->i, k->j."""
    return (all({t[k][l], t[l][k]} == {0, 2} for l in ng[k])
            and {l for l in ng[k] if t[k][l] == 2} == {i, j})


def refine(shape, ng, t, costs):
    """Apply the three matching arguments in odd.md before minimizing."""
    bounds = costs.copy()
    for i, (d, a) in enumerate(shape):
        if a == 5:
            # Two preserved double pairs and a mixed pair with no link.
            row = Counter((t[i][j], t[j][i]) for j in ng[i])
            if row[2, 0] == 2 and row[1, 2] == 1:
                bounds[i] = max(bounds[i], 5)
        if (d, a) == (2, 2):
            mixed = [j for j in ng[i] if t[i][j] == t[j][i] == 1]
            active = [k for k in ng[i] if t[i][k] == 0]
            if len(mixed) == len(active) == 2:
                # E_i = 0 would force a link to each active pair.
                if any(opposite_pair(ng, t, k, i, j) for k in active for j in mixed):
                    bounds[i] = max(bounds[i], 2)
    # mixed_case() checks the two labelled possibilities independently.
    return max(sum(bounds), 4 if shape == MIXED else 0)


if __name__ == "__main__":
    print("Assume no line on six grids. Check clique/ and density/ separately.")
    verify_resolutions()
    verify_products()
    census()
    pattern = "odd/bound_"
    mixed_case()
    rules = verify_shapes(pattern, refine=refine)
    extra = exclusions() | alternating_square()
    ensure(rules.keys().isdisjoint(extra), "overlapping local tables")
    ensure(int((BASE / f"{pattern}rate.txt").read_text(encoding="ascii")) == 0,
           "unexpected contraction term")
    weight = int((BASE / f"{pattern}mark.txt").read_text(encoding="ascii"))
    check(pattern, red_free_rule(rules | extra), 1302, odd_weight=weight)
    print("If there is no red line, n >= 1302.")
