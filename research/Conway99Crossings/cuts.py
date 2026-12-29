"""A cut identity for the corner vectors and the bound 1,308. See cuts.md."""

from collections import Counter, defaultdict
from itertools import combinations

import mates
from deficits import pair, verify_shapes
from moments import verify_products
from odd import alternating_square, mixed_case
from oriented import exclusions
from redfree import census, red_free_rule
from resolution import verify_resolutions
from separation import check
from verify import BASE, ensure


def conflict(ng, t):
    """Detect the norm-14 obstruction or inconsistent inner products."""
    opposite = defaultdict(set)
    perpendicular = set()
    triples = []
    for i, neighbours in enumerate(ng):
        out, inc, other = [], [], []
        for j in neighbours:
            xy = t[i][j], t[j][i]
            side = out if xy == (2, 0) else inc if xy == (0, 2) else other
            side.append(pair(i, j))
        if other:
            if len(other) == 1 and 1 in (len(out), len(inc)):
                a, b = other[0]
                if t[a][b] + t[b][a] == 3:
                    return "norm"
            continue
        perpendicular.update((e, f) for e in out for f in inc)
        perpendicular.update((f, e) for e in out for f in inc)
        for group in (out, inc):
            if len(group) == 2:
                e, f = group
                opposite[e].add(f)
                opposite[f].add(e)
            if len(group) == 3:
                triples.extend(combinations(group, 2))
    # The product in a three-term sum is -2, and two sign flips preserve it.
    if any((a, b) in perpendicular for e, f in triples
           for a in opposite[e] for b in opposite[f]):
        return "product"
    return None


def last_pair(shape, ng, t, costs):
    """The third matching cannot preserve exactly r-1 of the r remaining pairs."""
    total = sum(costs)
    for i, (_, a) in enumerate(shape):
        r = len(ng[i])
        links = sum(2 - t[j][i] for j in ng[i])
        if (3*a - costs[i]) // 2 - links == r - 1:
            total += 2
    return total


# Columns are i,j,t_ij,t_ji. The cut argument uses these two complete tables.
CUTS = {
    ((0, 2), (0, 3), (2, 3), (2, 6), (2, 8), (4, 4), (4, 4)):
        ("0111 0211 0302 0402 0502 0602 1211 1312 1402 1502 1602 2312 2402 3402", 8),
    ((0, 2), (1, 2), (2, 6), (2, 6), (3, 2), (4, 4), (4, 4)):
        ("0111 0202 0302 0411 0502 0602 1202 1311 1502 1602 2311 2411 3420", 6),
}


def cut_bound(shape, ng, t):
    if shape not in CUTS:
        return 0
    expected, bound = CUTS[shape]
    # Labels 5,6 are interchangeable in both rows. In the second row the
    # two (2,6) labels may also be swapped.
    orders = [list(range(7))]
    if shape[2] == shape[3]:
        orders.append([0, 1, 3, 2, 4, 5, 6])
    for p in orders:
        key = " ".join(f"{i}{j}{t[p[i]][p[j]]}{t[p[j]][p[i]]}"
                       for i, j in combinations(range(7), 2) if p[j] in ng[p[i]])
        if key == expected:
            return bound
    raise ValueError(f"uncovered table for {shape}")


def evaluator(totals):
    previous = mates.evaluator(totals)

    def evaluate(shape, ng, t, costs):
        old = previous(shape, ng, t, costs)
        if old is None:
            return None
        reason = conflict(ng, t)
        if reason:
            totals[reason] += 1
            return None
        new = max(old, last_pair(shape, ng, t, costs))
        cut = cut_bound(shape, ng, t)
        totals["last"] += new > old
        totals["cut"] += cut > new
        return max(new, cut)

    return evaluate


def read_rules(prefix):
    mixed_case()
    totals = Counter()
    rules = verify_shapes(prefix, refine=evaluator(totals))
    print("Additional tests:", *(f"{k}={totals[k]}" for k in
                                 ("clique", "cancel", "split", "kept", "raised")))
    print("Corner tests:", *(f"{k}={totals[k]}" for k in ("norm", "product", "last", "cut")))
    extra = exclusions() | alternating_square()
    ensure(rules.keys().isdisjoint(extra), "overlapping local tables")
    ensure(int((BASE / f"{prefix}rate.txt").read_text(encoding="ascii")) == 0,
           "unexpected contraction term")
    weight = int((BASE / f"{prefix}mark.txt").read_text(encoding="ascii"))
    return red_free_rule(rules | extra), weight


def verify(prefix):
    rule, weight = read_rules(prefix)
    check(prefix, rule, 1308, odd_weight=weight, limit_marks=True)


if __name__ == "__main__":
    print("Assume no line on six grids. Check clique/ and density/ separately.")
    verify_resolutions()
    verify_products()
    census()
    verify("cuts/bound_")
    print("If there is no red line, n >= 1308.")
