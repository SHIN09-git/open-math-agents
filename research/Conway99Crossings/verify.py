"""Check the local inequalities in README.md using integers and the standard library."""

from collections import defaultdict
from itertools import combinations, combinations_with_replacement, product
from math import comb
from pathlib import Path

DEGREES = (1, 2, 3, 4, 6)
BASE = Path(__file__).resolve().parent
# Every coefficient is multiplied by Q. See the two inequalities in the note.
Q = 49500
B = 16669
C0, C1 = 40456, 6740
U = {3: 6929, 4: 7118}
F = {
    1: dict(zip(DEGREES, (7118, 7118, 7118, 7118, 1924))),
    2: dict(zip(DEGREES, (6929, 905, 6929, 7118, 7759))),
}
ALPHA, BETA = 407000, -3500000


def ensure(condition, *details):
    if not condition:
        raise ValueError(details)


def point_graphs():
    """Label in nondecreasing degree order. At i, choose all edges to later vertices."""
    deg = [0] * 7
    edges = []

    def visit(i):
        if i == 7:
            yield tuple(deg), frozenset(edges)
            return
        for size in range(7 - i):
            degree = deg[i] + size
            if degree == 5 or (i and degree < deg[i - 1]):
                continue
            deg[i] += size
            for neighbors in combinations(range(i + 1, 7), size):
                for j in neighbors:
                    deg[j] += 1
                    edges.append((i, j))
                yield from visit(i + 1)
                for j in neighbors:
                    deg[j] -= 1
                    edges.pop()
            deg[i] -= size

    return visit(0)


def point_slack(deg, edges, weights, keys):
    e = len(edges)
    m = comb(e, 2) - sum(comb(i, 2) for i in deg)
    r = min(2, deg.count(6))
    z = deg.count(0)
    y = z + deg.count(1)
    h = sum(deg[i] == deg[j] == 1 for i, j in edges)
    p0 = z * (z - 1) + 2 * (z == 2)
    p1 = y * (y - 1) - 2 * h + 2 * (y == 2 and h == 0)
    total = 4 * B * m + C0 * p0 + C1 * p1
    theta = [
        2 * B * (d > 0) + min(2, d) * U.get(d, 0) + C0 * (d == 0) + C1 * (d <= 1)
        for d in deg
    ]
    for i, j in edges:
        a, b = deg[i], deg[j]
        k = e + 1 - a - b
        keys[a, b].add((k, r))
        total += weights[a, b, k, r]
        for v, x, t in ((i, a, b), (j, b, a)):
            if x in F:
                theta[v] += F[x][t]
    for i, j in combinations(range(7), 2):
        if (i, j) not in edges:
            x, y = theta[i], theta[j]
            total -= 2 * max(x, y, x + y - Q)
    return total - ALPHA * e - BETA


def templates():
    lines = combinations_with_replacement(DEGREES, 3)
    return combinations_with_replacement(lines, 2)


def grid_slack(grid, weights, prices, keys):
    """Minimize over the local type and the chosen direction separately at each cell."""
    rows, cols = grid
    surplus = 0
    for side in (0, 1):
        for d in grid[side]:
            if d == 6:
                continue
            extra = sum(
                prices.get((side, d, t), 0) - F.get(d, {}).get(t, 0)
                for t in grid[1 - side]
            )
            surplus -= (12 - 2 * d) * max(0, extra)
    for i, j in product(rows, cols):
        a, b = sorted((i, j))
        scores = []
        for k, r in keys[a, b]:
            bonus = 1 if r != 1 else 2 * (6 in (i, j))
            for side, through, tip in ((0, i, j), (1, j, i)):
                hit = list(grid[side])
                hit.remove(through)
                if k and 6 in hit:
                    continue
                cost = sum(
                    U.get(d, 0) + (d == 1) * B * bonus + prices.get((side, d, tip), 0)
                    for d in hit
                )
                scores.append(k * cost - weights[a, b, k, r])
        if not scores:
            return None  # The grid would have an impossible cell.
        surplus += min(scores)
    return surplus


def read_tables(prefix=""):
    weights, prices = {}, defaultdict(dict)
    for line in (BASE / f"{prefix}cells.txt").read_text(encoding="ascii").splitlines():
        i, j, k, r, w = map(int, line.split())
        ensure((i, j, k, r) not in weights, line)
        weights[i, j, k, r] = w
    for line in (BASE / f"{prefix}tips.txt").read_text(encoding="ascii").splitlines():
        row, col, *terms = line.split()
        grid = tuple(map(int, row)), tuple(map(int, col))
        for term in terms:
            tag, value = term.split("=")
            side, d, t = map(int, tag)
            ensure(side in (0, 1) and d in grid[side] and t in grid[1 - side], line)
            ensure(d != 6 and int(value) > 0 and (side, d, t) not in prices[grid], term)
            prices[grid][side, d, t] = int(value)
    return weights, prices


def main():
    weights, prices = read_tables()
    keys = defaultdict(set)
    ensure(all(x >= 0 for x in (B, C0, C1, *U.values())), "negative multiplier")
    points = [point_slack(d, e, weights, keys) for d, e in point_graphs()]
    ensure(min(points) > 0, "point slack", min(points))
    ensure(sum(map(len, keys.values())) == len(weights), "unused cell weight")
    print(f"{len(points)} ordered point graphs, {len(weights)} cell types")
    print(f"Minimum point slack = {min(points)}")
    grids = list(templates())
    ensure(set(prices) <= set(grids), "unknown grid")
    slacks = [grid_slack(g, weights, prices[g], keys) for g in grids]
    possible = [s for s in slacks if s is not None]
    ensure(min(possible) > 0, "grid slack", min(possible))
    print(f"{len(grids)} grid templates, {len(possible)} pass the cell test")
    print(f"Minimum grid slack = {min(possible)}")
    ensure(9 * ALPHA == 74 * Q and 99 * BETA == -7000 * Q, "slope or intercept")
    print("D > 74g - 7000, or n > 28g - 1421")
    lower = 855 * ALPHA + 99 * BETA
    print(f"At g = 95, Q D > {lower} and Q = {Q}")
    ensure(2079 - 9 * 94 == 1233 and 28 * 95 - 1421 == 1239, "final bound")
    print("Together with D >= 0 this proves n >= 1233.")


if __name__ == "__main__":
    main()
