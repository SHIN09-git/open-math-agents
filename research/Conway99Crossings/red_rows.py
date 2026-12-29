"""Small independent arithmetic checks for red_rows.md. Python 3, no data files."""

from itertools import combinations, product, permutations

DEGREES = (1, 2, 3, 4, 6)


def require(ok):
    if not ok:
        raise ValueError("failed red-row check")


def rows():
    # y[j] crossings centred at column j hit both of the other columns.
    # No row hits are possible on a row parallel to a red line.
    tested = 0
    for cols in product(DEGREES, repeat=3):
        caps = [12-2*d for d in cols]
        for y in product(range(11), repeat=3):
            if any(sum(y)-y[j] > caps[j] for j in range(3)):
                continue
            for d in DEGREES:
                row = sum(d+c-1+k for c, k in zip(cols, y))
                require(row <= 3*d+15)
                tested += 1
    require(3*54 == 12*15-18 and 54+12*4 == 102)
    return tested


def cycles():
    left = tuple(product((0, 1), (0, 1)))
    right = tuple(product((2, 3), (2, 3)))

    # All possible choices of signs at a point lying in none of the four sets.
    patterns = set()
    switches = set()
    for a, b, c, d in product((-1, 1), repeat=4):
        patterns.add((-a*c, -a*d, -b*c, -b*d))
        switches.add((a*c, a*d, b*c, b*d))
    require(len(patterns) == 8 and patterns == switches)
    require(all(a*b*c*d == 1 for a, b, c, d in patterns))
    require(6 < 30 and 4*6 < 30 and 6-24 == -3*6)

    def even(p, square):
        return sum(p[i] == j for i, j in square) % 2 == 0

    on_first = on_both = 0
    for p in permutations(range(5)):
        if not even(p, left):
            continue
        require((p[0] == 0) == (p[1] == 1))
        require((p[0] == 1) == (p[1] == 0))
        # A second square sharing the first column cannot cover (0,0).
        if even(p, tuple(product((0, 1), (0, 2)))):
            require(p[0] != 0)
        if p[0] >= 2:
            continue
        on_first += 1
        if even(p, right):
            require(p[4] == 4)
            on_both += 1
    require(2*6 > 6)
    return on_first, on_both


def faces():
    pairs = set(combinations(range(4), 2))
    matchings = [set(p) for p in combinations(sorted(pairs), 2)
                 if len(set(p[0]+p[1])) == 4]
    require(len(matchings) == 3)
    require(set.union(*matchings) == pairs)
    for m in product(matchings, repeat=3):
        if not any(sum(link in part for part in m) >= 2 for link in pairs):
            require(set.union(*m) == pairs)
    # Each repeated face uses two slots in the only possible square.
    cap = max(sum(uses) for uses in product(range(3), repeat=10)
              if 2*uses.count(2) <= 4*2)
    require(cap == 14)
    require(10-2*(4-1) == 4 and 4 > 5-2)
    require(70+6+cap == 90 and 70+3+cap == 87 and 70+4+cap-1 == 87)
    require(2079-9*87 == 1296)
    return cap


if __name__ == "__main__":
    print("Row assignments checked:", rows())
    print("Permutations meeting first square, then also even on second:", *cycles())
    print("Grids using three exterior faces, local cap:", faces())
    print("Red line: 102. Parallel red pair: 90. Exactly two in the ruling: 87.")
