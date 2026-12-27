"""Independently check colourings, tables and orbit coverage by direct enumeration."""

from itertools import combinations, permutations, product
from math import comb

import prepare
from prepare import require

V = tuple(range(36))
N = [
    {(x + 18) % 36, (x // 18) * 18 + (x + 1) % 18, (x // 18) * 18 + (x - 1) % 18}
    for x in V
]


def all_colours():
    """Colour whole columns, discarding an option once it violates a completed vertex."""
    options = tuple(product(range(3), repeat=2))

    def visit(seq):
        if len(seq) == 18:
            c = tuple(a for a, _ in seq) + tuple(b for _, b in seq)
            if all(len({c[j] for j in z}) == 3 for z in N):
                yield c
            return
        for nxt in options:
            if len(seq) > 1:
                a, b = seq[-2]
                u, v = seq[-1]
                if len({a, v, nxt[0]}) != 3 or len({b, u, nxt[1]}) != 3:
                    continue
            yield from visit(seq + [nxt])

    return set(visit([]))


def motions(c):
    for direction, shift, exchange in product((-1, 1), range(18), (0, 1)):
        g = tuple(18 * (exchange ^ (i // 18)) + (direction * i + shift) % 18 for i in V)
        require(all({g[j] for j in N[i]} == N[g[i]] for i in V), "bad motion")
        for pi in permutations(range(3)):
            yield g, tuple(pi[c[g[i]]] for i in V)


def verify(case, data):
    lines = iter(data.serialized.decode().splitlines())

    def line():
        return tuple(map(int, next(lines).split()))

    n, k, size = line()
    c = line()
    u = [line() for _ in V]
    q = [line() for _ in V]
    a = [line() for _ in V]
    group = [line() for _ in range(size)]
    rows = [line() for _ in range(n)]
    reps = line()
    require(next(lines, None) is None and len(reps) == k, "table length")
    valid = {g for g, t in motions(c) if t == c}
    require(len(group) == len(valid) and set(group) == valid, "wrong symmetry list")
    for i, j in product(V, V):
        require(a[i][j] == (i in N[j]), "wrong graph")
        want = 10 if i == j else 2 - a[i][j] - (c[i] == c[j]) - len(N[i] & N[j])
        require(0 <= want == q[i][j], "wrong pair quota")
        h = lambda k: 27 * (i == k) - 9 * (i in N[k]) + 1
        require(sum(h(v) * u[v][j] for v in V) == 9 * prepare.F * (i == j), "bad inverse")

    actual = {tuple(r[2:]): (r[0], r[1]) for r in rows}
    require(len(actual) == n, "duplicate row")
    bits = [1 << x for x in V]
    colours = [sum(bits[i] for i in V if c[i] == col) for col in (0, 1)]
    closed = [sum(bits[j] for j in b | {i}) for i, b in enumerate(N)]
    forbid = [sum(bits[j] for j in V if q[i][j] == 0) for i in V]
    total = matches = local = 0
    for six in combinations(V, 6):
        total += 1
        i, j, l, s, t, w = six
        mask = bits[i] | bits[j] | bits[l] | bits[s] | bits[t] | bits[w]
        if (mask & colours[0]).bit_count() != 2 or (mask & colours[1]).bit_count() != 2:
            continue
        if any(mask & forbid[x] for x in six) or any((z & mask).bit_count() > 2 for z in closed):
            continue
        local += 1
        score = 10 * prepare.F // 3 - sum(u[x][y] for x in six for y in six)
        if score >= 0:
            require(six in actual and actual[six][0] == score, f"missing row {six}")
            matches += 1
    require(matches == n and total == comb(36, 6), "wrong row count")
    orbits = []
    for index, r in enumerate(reps):
        six = rows[r][2:]
        orbit = {tuple(sorted(g[x] for x in six)) for g in group}
        require(all(actual[t] == (rows[r][0], index) for t in orbit), "inconsistent orbit")
        orbits.append(len(orbit))
        count = sum(y in N[x] for x, y in combinations(six, 2))
        require((count <= 1) == (index in data.centres), "wrong root selection")
    require(sum(orbits) == n, "uncovered rows")
    print(f"{case}: {total:,} six-sets -> {local:,} local -> {matches:,} PSD -> "
          f"{len(reps):,} orbits -> {len(data.centres):,} centres", flush=True)
    return c


def main():
    prepare.check_prism()
    print("In phase:", prepare.in_phase(), flush=True)
    colours = all_colours()
    print(f"{len(colours)} labelled colourings", flush=True)
    covered = set()
    for case in ("in phase", "A", "B"):
        c = (0, 1, 2) * 12 if case == "in phase" else verify(case, prepare.build(case))
        images = {t for _, t in motions(c)}
        require(not covered & images, "duplicate colour orbit")
        covered |= images
    require(covered == colours, "unclassified colouring")
    print("Checked every colouring and every row, including all orbit assignments.")


if __name__ == "__main__":
    main()
