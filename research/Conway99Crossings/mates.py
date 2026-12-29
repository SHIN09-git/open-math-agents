"""Four remaining mate pairs and cancellation on the other five labels. See mates.md."""

from collections import Counter
from itertools import combinations

from deficits import pair, verify_shapes
from four import has_four
from moments import verify_products
from odd import alternating_square, mixed_case, refine
from oriented import exclusions
from redfree import census, red_free_rule
from resolution import verify_resolutions
from separation import check
from verify import BASE, ensure


def cancellation(edges, ng, t):
    """Apply the vector sum for every pair, allowing all disjoint cancellations."""
    opposite = {e: set() for e in edges}
    orthogonal = set()
    for i, neighbours in enumerate(ng):
        if not all({t[i][j], t[j][i]} == {0, 2} for j in neighbours):
            continue
        out, inc = ([pair(i, j) for j in neighbours if t[i][j] == a] for a in (2, 0))
        orthogonal.update(frozenset((e, f)) for e in out for f in inc)
        for side in (out, inc):
            if len(side) == 2:
                e, f = side
                opposite[e].add(f)
                opposite[f].add(e)

    def forbidden(i, j, rest):
        if not rest:
            return True
        if len(rest) == 1:
            a, b = next(iter(rest))
            return 1 in (t[i][j], t[j][i], t[a][b], t[b][a])
        if len(rest) == 2 and rest in orthogonal and t[i][j]+t[j][i] < 4:
            return True
        return any(forbidden(i, j, rest - {e, f})
                   for e in rest for f in opposite[e] & rest if e < f)

    for i, j in edges:
        other = frozenset(e for e in edges if i not in e and j not in e)
        if forbidden(i, j, other):
            return False
    return True


def four_pairs(ng, t, i):
    """Return None if impossible, otherwise a lower bound for E_i."""
    labels = ng[i]
    if len(labels) != 4:
        return 0
    reverse = sum(t[j][i] for j in labels)
    forced = any(t[j][i] == 1 and t[k][i] == 2 and ng[k] == {i, j}
                 for j in labels for k in labels)
    if forced and reverse < 6:
        return None
    if reverse != 6:
        return 0
    a = sum(t[i][j] for j in labels)
    if a == 3 and forced:
        return 3
    if a == 4:
        return 4
    if a == 5 and any((t[i][j], t[j][i]) == (2, 0) for j in labels):
        return 7
    return 0


def evaluator(totals):
    def evaluate(shape, ng, t, costs):
        edges = frozenset((i, j) for i in range(7) for j in ng[i] if i < j)
        if has_four(edges):
            totals["clique"] += 1
            return None
        if not cancellation(edges, ng, t):
            totals["cancel"] += 1
            return None
        other = [four_pairs(ng, t, i) for i in range(7)]
        if None in other:
            totals["split"] += 1
            return None
        old = refine(shape, ng, t, costs)
        new = sum(max(x, y) for x, y in zip(costs, other))
        totals["kept"] += 1
        totals["raised"] += new > old
        return max(old, new)

    return evaluate


def verify(prefix):
    mixed_case()
    totals = Counter()
    rules = verify_shapes(prefix, refine=evaluator(totals))
    print("Additional tests:", *(f"{k}={totals[k]}" for k in
                                 ("clique", "cancel", "split", "kept", "raised")))
    extra = exclusions() | alternating_square()
    ensure(rules.keys().isdisjoint(extra), "overlapping local tables")
    ensure(int((BASE / f"{prefix}rate.txt").read_text(encoding="ascii")) == 0,
           "unexpected contraction term")
    weight = int((BASE / f"{prefix}mark.txt").read_text(encoding="ascii"))
    check(prefix, red_free_rule(rules | extra), 1305, odd_weight=weight)


if __name__ == "__main__":
    print("Assume no line on six grids. Check clique/ and density/ separately.")
    verify_resolutions()
    verify_products()
    census()
    verify("mates/bound_")
    print("If there is no red line, n >= 1305.")
