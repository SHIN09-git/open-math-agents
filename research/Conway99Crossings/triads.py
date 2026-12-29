"""Verify the bound n >= 1326 in triads.md with integer arithmetic."""

from collections import Counter
from itertools import combinations, permutations, product

import capacity as cap
import cuts
import oriented
from deficits import verify_shapes
from four import has_four
from moments import verify_products
from odd import alternating_square, mixed_case
from resolution import verify_resolutions
from verify import ensure
from zero import representatives

LABELS = range(7)
PAIRS = tuple(combinations(LABELS, 2))

# Complete deficit tables, one per row of the cut argument in triads.md.
# Values are bounds for P. A missing bound means a contradiction.
TRIANGLES = {
    "02 02 24 26 28 44 44": (
        "0111 0211 0302 0402 0502 0602 1211 1302 1402 1502 1602 2322 2402 3402", 8),
    "02 02 26 26 26 44 44": (
        "0111 0202 0302 0411 0502 0602 1202 1302 1411 1502 1602 2322 2402 3402", None),
    "02 22 24 26 44 44 44": (
        "0111 0211 0302 0402 0502 0602 1211 1302 1402 2322 2502 3602", 8),
    "03 12 23 28 32 44 44": (
        "0111 0211 0302 0411 0502 0602 1211 1302 1502 1602 2302 2411 3420", 4),
    "03 12 24 28 32 44 44": (
        "0111 0212 0302 0411 0502 0602 1211 1302 1502 1602 2302 2411 3420", 5),
}
DIRECTED = ((1, 0), (1, 4), (2, 4), (3, 6), (3, 6), (4, 0), (4, 4))
PRODUCTS = {
    "10 20 30 40 60 21 31 41 15 32 62 45": ((3, 3, 1), (7, 3, 1)),
    "10 20 30 40 60 12 31 41 61 32 25 45": ((2, 2, 1), (6, 2, 1)),
    "10 20 30 40 60 21 31 15 61 32 42 45": (
        (0, 0, -1), (0, 1, 1), (0, 9, -1), (2, 0, 1), (4, 0, 1),
        (7, 9, 1), (9, 0, -1), (10, 0, 1), (11, 9, -1)),
}


def transported():
    """Only permute equal labels. A reversal also swaps the deficits."""
    out = {}
    for text, (table, bound) in TRIANGLES.items():
        shape = tuple(tuple(map(int, k)) for k in text.split())
        classes = [tuple(i for i in LABELS if shape[i] == v) for v in sorted(set(shape))]
        for parts in product(*(permutations(group) for group in classes)):
            p = sum(parts, ())
            words = []
            for k in table.split():
                i, j, x, y = map(int, k)
                a, b = p[i], p[j]
                words.append((a, b, x, y) if a < b else (b, a, y, x))
            key = shape, tuple(sorted(words))
            ensure(key not in out or out[key] == bound, "overlapping cut tables")
            out[key] = bound
    return out


def grid_score(shape, ng):
    edges = [(i, j) for i, j in PAIRS if j not in ng[i]]
    value = 0
    for i, j in edges:
        k = len(edges)+1-shape[i][0]-shape[j][0]
        ensure(k >= 0, "negative number of crossings")
        transversals = (shape[i][1] == 0) + (shape[j][1] == 0)
        if not k:
            value -= 1 + (transversals > 0)
        elif transversals == 2:
            value += 4
    return value


def split_score(shape, ng, t):
    """Minimize the weighted sum on the two sides of each base line."""
    normal = at_zero = 0
    for i in LABELS:
        always = [j for j in ng[i] if t[j][i] == 2]
        once = [j for j in ng[i] if t[j][i] == 1]
        separate = (shape[i][1] == 2 and len(once) == 2 and all(t[i][j] == 1 for j in once))
        best = conditional = 1000
        for bits in product(range(2), repeat=len(once)):
            sides = [always + [j for j, s in zip(once, bits) if s == z] for z in range(2)]
            if any(len(side) == 1 for side in sides):
                continue
            value = 0
            for side in sides:
                ordinary = not any(shape[j][0] == 2 and shape[j][1] > 4 for j in side)
                for h in range(2):
                    low = sum(shape[j][0] <= h for j in side)
                    if low == 1 or len(side)-low == 1:
                        value += 4
                    if low == 1 and ordinary:
                        value += 3+h
            best = min(best, value)
            if not separate or bits[0] != bits[1]:
                conditional = min(conditional, value)
        if best == 1000:
            return None
        normal += best
        at_zero += conditional
    triples = combinations([i for i in LABELS if shape[i][1] == 2], 3)
    extra = max((sum(shape[i][0] > 0 for i in triple) for triple in triples
                 if all(j in ng[i] for i, j in combinations(triple, 2))), default=0)
    return normal, at_zero + 2*extra


def evaluator(totals):
    earlier = cuts.evaluator(totals)
    rules = transported()
    marked = {sh for sh, _ in rules}

    def evaluate(shape, ng, t, costs):
        e = earlier(shape, ng, t, costs)
        if e is None:
            return None
        if shape == DIRECTED:
            arcs = []
            for i, j in PAIRS:
                if j in ng[i]:
                    ensure({t[i][j], t[j][i]} == {0, 2}, "expected an orientation")
                    arcs.append((i, j) if t[i][j] == 2 else (j, i))
            swap = (0, 1, 2, 4, 3, 5, 6)
            labels = {oriented.label((p[i], p[j]) for i, j in arcs) for p in (LABELS, swap)}
            ensure(len(labels & PRODUCTS.keys()) == 1, "unknown orientation")
            totals["directed"] += 1
            return None
        e = max(e, cap.EARLIER.get(shape, 0), 8 if shape == cap.SECOND_PRODUCT else 0)
        if shape in marked:
            key = shape, tuple((i, j, t[i][j], t[j][i]) for i, j in PAIRS if j in ng[i])
            if key in rules:
                totals["triangles"] += 1
                if rules[key] is None:
                    return None
                e = max(e, rules[key])
        scores = split_score(shape, ng, t)
        if scores is None:
            return None
        s, z = scores
        score = 20*e + s
        if not e:
            score = min(z, 40+s)
        if shape == cap.FOUR_MIXED and e < 8:
            key = " ".join(f"{i}{j}{t[i][j]}{t[j][i]}" for i, j in PAIRS if j in ng[i])
            ensure(key == cap.SPECIAL and e == 6 and s == 16, "four mixed pairs")
            score = min(120+32, 160+s)
        return (score + 11*(cap.fiber_value(shape, ng, t)//4)
                + 8*cap.diagonal_credit(ng, t) + grid_score(shape, ng))

    return evaluate


def verify():
    mixed_case()
    earlier = oriented.exclusions() | alternating_square() | cap.check_arrows()
    for name, terms in PRODUCTS.items():
        count, minima = oriented.inequality(name, terms)
        print(name, "rows", count, "sum of minima", sum(minima))
    totals = Counter()
    rules = verify_shapes("triads/bound_", refine=evaluator(totals), deduct_base=False)
    print("Refinements", dict(sorted(totals.items())))
    ensure(totals["directed"] == 6 and totals["triangles"] == 12, "special cases")
    ensure(rules.keys().isdisjoint(earlier), "overlapping exclusions")
    rules.update(earlier)
    margins = []
    for deg, edges in representatives():
        f = frozenset(PAIRS) - edges
        if max(deg) > 4 or has_four(f):
            continue
        ng = [set() for _ in LABELS]
        for i, j in f:
            ng[i].add(j)
            ng[j].add(i)
        margin = cap.point(deg, edges, ng, rules, cap.TRIADS)
        ensure(margin >= 0, "point inequality", deg, edges, margin)
        margins.append(margin)
    ensure(len(margins) == 454, "point census")
    print(len(margins), "point graphs, minimum margin bound", min(margins))
    a = cap.TRIADS.slope
    gap = a*(2079-1323)-99*cap.TRIADS.offset
    ensure(a == 316 and gap == 9, "summation")
    print("316(n - 1323) >= 9, hence n >= 1326 by divisibility by 3.")


if __name__ == "__main__":
    print("Assume no red line. Check clique/ separately.")
    verify_resolutions()
    verify_products()
    verify()
