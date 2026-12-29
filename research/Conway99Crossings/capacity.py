"""Prove n >= 1,317 using only point inequalities. See capacity.md."""

from collections import Counter
from itertools import combinations, product
from math import comb

import cuts
import oriented
from bridges import singles
from deficits import assignments, complements, verify_shapes
from excess import charge
from four import has_four
from moments import verify_products
from odd import alternating_square, mixed_case
from resolution import verify_resolutions
from verify import ensure
from zero import representatives


# Two further signed product inequalities, in the convention of oriented.py.
ARROW = ((1, 0), (2, 4), (2, 4), (2, 8), (3, 0), (4, 4), (4, 4))
TERMS = {
    "10 20 30 50 60 21 31 14 32 52 34 64": (
        (0, 0, -1), (0, 1, -3), (1, 4, 2), (2, 2, 1), (3, 3, -1), (4, 1, 2),
        (4, 4, -1), (5, 2, -1), (5, 4, -3), (6, 4, 2), (10, 1, 2), (11, 1, -2),
    ),
    "10 20 30 50 60 31 14 51 32 24 62 34": (
        (0, 3, -2), (0, 4, 1), (1, 3, 1), (1, 4, -2), (2, 2, 1), (3, 1, 1),
        (3, 4, 1), (4, 0, 1), (4, 3, 1), (5, 1, 1), (5, 4, 1), (6, 4, -1),
        (7, 1, -1), (7, 4, -1), (8, 0, 1), (8, 3, 1), (9, 3, -1), (10, 0, -1),
        (10, 3, -1), (11, 2, -1), (11, 11, -1),
    ),
}


def check_arrows():
    d, a = zip(*ARROW)
    covers = Counter()
    graphs = 0
    for edges in complements(d):
        graphs += 1
        for t in assignments(edges, d, a):
            ensure(all({t[i][j], t[j][i]} == {0, 2} for i, j in edges), "mixed pair")
            arcs = [(i, j) if t[i][j] else (j, i) for i, j in edges]
            keys = set()
            for i, j in product((1, 2), (5, 6)):
                p = (0, i, 3-i, 3, 4, j, 11-j)
                keys.add(oriented.label((p[x], p[y]) for x, y in arcs))
            match = keys & TERMS.keys()
            ensure(len(match) == 1, "uncovered direction")
            covers.update(match)
    ensure(graphs == 82 and list(map(covers.get, TERMS)) == [4, 2], "direction census")
    for key, terms in TERMS.items():
        count, minima = oriented.inequality(key, terms)
        print(key, "copies", covers[key], "rows", count, "sum of minima", sum(minima))
    return {ARROW: None}


# Lower bounds on sum E, from cycle, neighbors and moments respectively.
EARLIER = {
    ((0, 0), (0, 4), (2, 4), (2, 4), (2, 8), (4, 4), (4, 4)): 6,
    ((0, 0), (0, 4), (2, 4), (2, 4), (3, 6), (3, 6), (4, 4)): 6,
    ((0, 0), (1, 4), (1, 4), (2, 4), (2, 8), (4, 4), (4, 4)): 8,
}
FOUR_MIXED = ((0, 2), (0, 2), (2, 4), (2, 6), (2, 6), (4, 4), (4, 4))
SPECIAL = "0111 0211 0302 0402 0502 0602 1211 1302 1402 1502 1602 2311 2411 3411"


def split_bounds(shape, ng, t):
    """Minimize the sum of both singleton counts, also under sum E = 0."""
    relaxed = at_zero = 0
    for i in range(7):
        fixed = [j for j in ng[i] if t[j][i] == 2]
        once = [j for j in ng[i] if t[j][i] == 1]
        separate = (shape[i][1] == 2 and len(once) == 2
                    and all(t[i][j] == 1 for j in once))
        best = conditional = 100
        for bits in product((0, 1), repeat=len(once)):
            sides = [fixed + [j for j, bit in zip(once, bits) if bit == k] for k in (0, 1)]
            if any(len(side) == 1 for side in sides):
                continue
            score = sum(sum(shape[j][0] <= h for j in side) == 1
                        for h in (0, 1) for side in sides)
            best = min(best, score)
            if not separate or bits[0] != bits[1]:
                conditional = min(conditional, score)
        if best == 100:
            return None
        relaxed += best
        at_zero += conditional
    return relaxed, at_zero


def evaluator(totals):
    previous = cuts.evaluator(totals)

    def evaluate(shape, ng, t, costs):
        lower = previous(shape, ng, t, costs)
        if lower is None:
            return None
        e = max(lower, EARLIER.get(shape, 0))
        scores = split_bounds(shape, ng, t)
        if scores is None:
            return None
        s, z = scores
        result = 5*e + 2*s
        if e == 0:
            # Positive total E is even here, since all line bounds are zero.
            result = min(2*z, 10 + 2*s)
            totals["separate"] += z > s
        if shape == FOUR_MIXED and e < 8:
            key = " ".join(f"{i}{j}{t[i][j]}{t[j][i]}" for i, j in combinations(range(7), 2)
                           if j in ng[i])
            ensure(key == SPECIAL and e == 6 and s == 4, "unexpected four-mixed table")
            result = max(result, min(5*6 + 2*8, 5*8 + 2*4))
            totals["four"] += 1
        return result

    return evaluate


def point(deg, edges, ng, rules):
    """Check every completion with negative preliminary margin at this point."""
    e = len(edges)
    m = comb(e, 2) - sum(comb(d, 2) for d in deg)
    target = 2*(21-e)
    fixed = 16*m - 9*target - 78*e + 602
    cap = [12-2*d for d in deg]
    options = [[(a, (9-4*min(2, d))*a + 5*charge(6-d, a))
                for a in range(cap[i]+1) if a != 1] for i, d in enumerate(deg)]

    # Ignore all constraints on the remaining values except their minimum sum.
    dp = [[10**9]*(target+1) for _ in range(8)]
    dp[7][0] = 0
    for i in reversed(range(7)):
        for n in range(target+1):
            dp[i][n] = min(c + dp[i+1][max(0, n-a)] for a, c in options[i])
    if fixed + dp[0][target] >= 0:
        return fixed + dp[0][target]

    # A set must still cover twice the number of internal nongrid pairs in
    # every superset, even if all additional labels attain their caps.
    masks = [sum(1 << j for j in v) for v in ng]
    demand = [sum((v & s).bit_count() for i, v in enumerate(masks) if (s >> i) & 1)
              for s in range(128)]
    for i in range(7):
        for s in range(128):
            if not s & (1 << i):
                demand[s] = max(demand[s], demand[s | (1 << i)] - cap[i])
    values = [0]*7
    sums = [0]*128

    def visit(i, cost, total):
        margin = cost + dp[i][max(0, target-total)]
        if margin >= 0:
            return margin
        if i == 7:
            if any(values[j] < sum((values[k] < 4) + (values[k] == 0) for k in ng[j])
                   for j in range(7)):
                return 10**9
            basic = sum(charge(6-d, a) for d, a in zip(deg, values))
            s = singles(deg, ng, values, 0) + singles(deg, ng, values, 1)
            k = 5*max(basic, 2*(total-target)) + 2*s
            shape = tuple(sorted(zip(deg, values)))
            other = rules.get(shape, 0)
            if other is None:
                return 10**9
            return cost - 5*basic + max(k, other)

        best = 10**9
        bit = 1 << i
        for a, c in options[i]:
            for s in range(bit):
                sums[bit+s] = sums[s] + a
                if sums[bit+s] < demand[bit+s]:
                    break
            else:
                values[i] = a
                best = min(best, visit(i+1, cost+c, total+a))
        return best

    return visit(0, fixed, 0)


def verify(prefix):
    mixed_case()
    earlier = oriented.exclusions() | alternating_square() | check_arrows()
    totals = Counter()
    rules = verify_shapes(prefix, refine=evaluator(totals), deduct_base=False)
    print("Refinements", dict(sorted(totals.items())))
    ensure(rules.keys().isdisjoint(earlier), "overlapping exclusions")
    rules.update(earlier)
    pairs = frozenset(combinations(range(7), 2))
    margins = []
    for d, edges in representatives():
        f = pairs - edges
        if max(d) > 4 or has_four(f):
            continue
        ng = [set() for _ in d]
        for i, j in f:
            ng[i].add(j)
            ng[j].add(i)
        margin = point(d, edges, ng, rules)
        ensure(margin >= 0, "point inequality", d, edges, margin)
        margins.append(margin)
    ensure(len(margins) == 454, "point census")
    print(len(margins), "point graphs, minimum margin bound", min(margins))
    gap = 78*(2079-1314) - 99*602
    ensure(9+6*5 == 39 and 2*39 == 78 and gap == 72, "summation")
    print("78(n - 1314) >= 72, hence n >= 1317 by divisibility by 3.")


if __name__ == "__main__":
    print("Assume no red line. Check clique/ separately.")
    verify_resolutions()
    verify_products()
    verify("capacity/bound_")
