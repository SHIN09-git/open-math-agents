"""Small independent checks of the numerical steps of red_cube.md. Python 3.10+."""

from collections import Counter
from itertools import combinations, product
from math import prod


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def coordinates():
    """Use masks of complemented contact sets, before the linear change of basis."""
    full = 63
    table = (4, -2, 1, 1, -2, 4, -5)

    def convert(b):
        return b ^ (full if b.bit_count() % 2 else 0)

    positions = Counter()
    for b in range(64):
        x = convert(b)
        require(convert(x) == b, "involution")
        f = table[x.bit_count()]
        for i in range(6):
            y = convert(b ^ (full ^ (1 << i)))
            require(y == x ^ (1 << i), "direction")
            other = 1 if b & (1 << i) else -2
            require(f + table[y.bit_count()] + other == 0, "three rows")
        if -2 <= f <= 1:
            # A perfect matching allows at most one common contact per matched pair.
            if f == -2 and 6 - b.bit_count() > 1:
                continue
            positions[x.bit_count()] += 1
    require(positions == {1: 6, 2: 15, 3: 20}, "distances")
    return sum(positions.values())


def signs():
    """Check all eight sign choices and every subset of the six labelled lines."""
    rows = tuple(tuple((-1)**((x & ~(1 << i)).bit_count()) for i in range(3))
                 for x in range(6))
    require(all(prod(r) == 1 for r in rows), "six positive lines")
    grids = [(a, b, (a ^ b).bit_length()-1) for a, b in combinations(range(6), 2)
             if (a ^ b).bit_count() == 1]
    require(len(grids) == 7, "rectangle")
    valid = {}
    for sig in product((-1, 1), repeat=3):
        choices = [bits for bits in product((0, 1), repeat=6)
                   if all(bits[a]+bits[b]+(sig[i] == rows[a][i]) == 1
                          for a, b, i in grids)]
        if choices:
            valid[sig] = choices
            if sig[0] == -1:
                require(sig[1] == sig[2] and all(sum(t) == 1 for t in choices), "negative side")
            else:
                require(all(sum(t) == 2 for t in choices), "positive side")
    # Pairwise margins are 15. Choosing one cell fixes the entire 2 by 2 by 2 table.
    possible = []
    inside = Counter(rows)
    for k in range(16):
        rest = {s: (k if prod(s) == 1 else 15-k) - 3*inside[s]
                for s in product((-1, 1), repeat=3)}
        if min(rest.values()) < 0 or any(n and s not in valid for s, n in rest.items()):
            continue
        v = sum(n for s, n in rest.items() if s[0] == 1)
        y = sum(n for s, n in rest.items() if prod(s) == 1)
        possible.append((v, y))
    require(possible == [(24, 6)] and 24 > 3*6, "incidence gap")
    # Three equal and five opposite signs in each column imply the same parity
    # for all eight choices of the signs at the vertex itself.
    for s in product((-1, 1), repeat=3):
        require(prod(t**3*(-t)**5 for t in s) == -1, "neighbour parity")
    return len(valid), possible[0]


def components():
    """Allow even disconnected masks around a fixed vertex of degree at least three."""
    pairs = [v for v in range(64) if v.bit_count() == 2]
    hist = Counter()
    for d in range(3, 7):
        singles = range(d)
        for m in range(1 << len(pairs)):
            # There are at most five pairwise intersecting pairs on six symbols.
            # Do not use this bound to prune the loop.
            sets = [v for j, v in enumerate(pairs) if m >> j & 1]
            if any(not (x & y) for x, y in combinations(sets, 2)):
                continue
            for extra in ((), (7,)) if d == 3 else ((),):
                vertices = {0, *(1 << j for j in singles), *sets, *extra}
                if any((x ^ y).bit_count() > 3 for x, y in combinations(vertices, 2)):
                    continue
                edges = [(x, y) for x, y in combinations(vertices, 2) if (x ^ y).bit_count() == 1]
                if any(sum((x ^ (1 << i)) in vertices and (y ^ (1 << i)) in vertices
                           for i in range(6) if (1 << i) != (x ^ y)) > 1 for x, y in edges):
                    continue
                gap = len(vertices) - len(edges)
                require(gap >= 0, "component density")
                hist[d, gap] += 1
    require(min(g for _, g in hist) == 0, "sharp local count")
    return sum(hist.values())


def bounds():
    count = 0
    for m in range(21):
        for g in range(6, 67 + m):
            for r in range(3*(66+m-g)+1):
                slack = 3*(66+m-g) - r
                lower = 90 - 2*r - slack
                require(g <= 86 and lower >= 90 - 6*(86-g), "row slack")
                require(2*(2079-9*g) + lower >= 2*(1866-6*g) >= 2700, "line pairs")
                count += 1
    return count


if __name__ == "__main__":
    print("Nonzero coordinate masks:", coordinates())
    print("Outside sign triples and (|V|, |Y|):", signs())
    print("Local cube masks:", components())
    print("Values of (m, g, r):", bounds())
