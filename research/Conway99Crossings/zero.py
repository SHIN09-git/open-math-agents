"""Check the additional point and grid inequalities for zero excess."""
from collections import defaultdict
from itertools import combinations_with_replacement, permutations, product
from math import comb

from verify import ensure, point_graphs, read_tables

LABELS = (1, 2, 3, 4, 5, 6)
DEG = (0, 1, 2, 3, 4, 2, 6)
LOW = (0, 0, 0, 0, 0, 8, 0)
CAP = (12, 10, 4, 6, 4, 8, 0)
B = 41148
U = {3: 17768, 4: 18375}
F = {
    (i, j): f
    for i, row in enumerate((
        (0, 0, 0, 0, 0, 0),
        (21607, 18375, 18375, 18375, 13551, 1994),
        (21118, 13376, 11737, 16333, -765, 20636),
        (4755, -257, 370, 607, -3375, 0),
        (0, 0, 0, -52, -7388, 0),
        (44669, 0, 0, 0, 0, 0),
        (0, 0, 0, 0, 0, 0),
    ))
    for j, f in enumerate(row, 1)
}
ALPHA, BETA = 1_000_000, -8_540_000


def representatives():
    """Use the first graph of each orbit under permutations within degree classes."""
    seen = set()
    for deg, edges in point_graphs():
        if edges in seen:
            continue
        groups = [permutations(i for i in range(7) if deg[i] == d) for d in sorted(set(deg))]
        for parts in product(*groups):
            image = sum(parts, ())
            seen.add(frozenset((min(image[i], image[j]), max(image[i], image[j]))
                               for i, j in edges))
        yield deg, edges


def possible_scores(deg, edges):
    """Necessary conditions for the 7 integers w = a/2 at zero excess."""
    r = tuple(6 - d for d in deg)
    allowed = [tuple(w for w in range(n + 1) if w != n - 1) for n in r]
    nongrid = [[i for i in range(7) if i != j and (min(i, j), max(i, j)) not in edges]
               for j in range(7)]
    # slack[S] = total score on S minus the number of internal nonedges.
    mask = [sum(1 << j for j in ng) for ng in nongrid]
    need = [[(s & mask[i]).bit_count() for s in range(1 << i)] for i in range(7)]
    slack = [0] * 128
    w = [0] * 7
    remaining = [sum(r[i + 1:]) for i in range(7)]

    def mixed_test():
        if 1 not in w:
            return True
        maybe = {i for i in range(7) if 0 < w[i] < r[i] and (w[i] != 2 or r[i] >= 5)}
        while True:
            nxt = {i for i in maybe
                   if sum(j in maybe for j in nongrid[i]) >= (4 if w[i] == 2 else 2)}
            if nxt == maybe:
                return all(v != 1 or i in maybe for i, v in enumerate(w))
            maybe = nxt

    def visit(i, target):
        if i == 7:
            if target == 0 and mixed_test():
                yield tuple(w)
            return
        for value in allowed[i]:
            if not 0 <= target - value <= remaining[i]:
                continue
            if any(value + w[j] < 2 for j in nongrid[i] if j < i):
                continue
            for s, cost in enumerate(need[i]):
                new = slack[s] + value - cost
                if new < 0:
                    break
                slack[s + (1 << i)] = new
            else:
                w[i] = value
                yield from visit(i + 1, target - value)

    yield from visit(0, 21 - len(edges))


def point_slack(deg, edges, w, weights, keys):
    e = len(edges)
    m = comb(e, 2) - sum(comb(d, 2) for d in deg)
    r = min(2, deg.count(6))
    labels = [5 if (d == 2 and v == 4) else d for d, v in zip(deg, w)]
    theta = [2 * B * (d > 0) + min(2, d) * U.get(s, 0)
             for d, s in zip(deg, labels)]
    total = 4 * B * m
    for i, j in edges:
        a, b = labels[i], labels[j]
        k = e + 1 - deg[i] - deg[j]
        x, y = sorted((a, b))
        keys[x, y].add((k, r))
        total += weights[x, y, k, r]
        theta[i] += F.get((a, b), 0)
        theta[j] += F.get((b, a), 0)
    total -= 2 * sum(t * v for t, v in zip(theta, w))
    return total - ALPHA * e - BETA


def templates():
    lines = combinations_with_replacement(LABELS, 3)
    return combinations_with_replacement(lines, 2)


def grid_slack(grid, weights, prices, keys):
    """Independent worst case per cell. Missing directions cannot be used."""
    surplus = 0
    for side in (0, 1):
        for d in grid[side]:
            extra = sum(prices.get((side, d, t), 0) - F.get((d, t), 0)
                        for t in grid[1 - side])
            surplus -= max(CAP[d] * extra, LOW[d] * extra)
    for i, j in product(*grid):
        a, b = sorted((i, j))
        scores = []
        for k, r in keys[a, b]:
            bonus = 1 if r != 1 else 2 * (6 in (i, j))
            for side, through, tip in ((0, i, j), (1, j, i)):
                hit = list(grid[side])
                hit.remove(through)
                if k and any(CAP[s] == 0 for s in hit):
                    continue
                cost = sum(U.get(d, 0) + (DEG[d] == 1) * B * bonus
                           + prices.get((side, d, tip), 0) for d in hit)
                scores.append(k * cost - weights[a, b, k, r])
        if not scores:
            return None
        surplus += min(scores)
    return surplus


def main():
    weights, prices = read_tables("zero_")
    keys = defaultdict(set)
    ensure(min(B, *U.values()) >= 0, "negative multiplier")
    count = 0
    slacks = []
    for deg, edges in representatives():
        count += 1
        for w in possible_scores(deg, edges):
            slacks.append(point_slack(deg, edges, w, weights, keys))
    ensure(min(slacks) > 0, "point slack", min(slacks))
    ensure(sum(map(len, keys.values())) == len(weights), "unused cell weight")
    print(f"{count} graph representatives, {len(slacks):,} local score assignments")
    print(f"{len(weights)} cell types. Minimum point slack = {min(slacks)}")
    grids = list(templates())
    ensure(set(prices) <= set(grids), "unknown template")
    values = [grid_slack(g, weights, prices[g], keys) for g in grids]
    possible = [s for s in values if s is not None]
    ensure(min(possible) > 0, "grid slack", min(possible))
    print(f"{len(grids)} grid templates, {len(possible)} pass the cell test")
    print(f"Minimum grid slack = {min(possible)}")
    gap = 9 * 94 * ALPHA + 99 * BETA
    ensure(gap > 0 and ALPHA > 0, "no contradiction")
    print(f"At D = 0 and g = 94, summation would give 0 > {gap}.")
    print("D = 0 implies g <= 93. Together with verify.py this gives n >= 1236.")


if __name__ == "__main__":
    main()
