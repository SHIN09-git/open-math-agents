"""Finish the four-line obstruction from the output of covers.cpp. Python 3.10+."""

import sys
from collections import Counter
from itertools import combinations, permutations, product

X = range(12)
CELLS = range(4)
PAIRS = tuple(combinations(X, 2))
ALL = (1 << 12) - 1


def ensure(condition, message):
    if not condition:
        raise ValueError(message)


def join(graph, i, j):
    ensure(i != j and not graph[i] >> j & 1, "repeated edge")
    graph[i] |= 1 << j
    graph[j] |= 1 << i


def support(row):
    """Return the adjacency masks on H. Vertex numbers agree with covers.cpp."""
    graph = list(row) + [0] * 7
    for i in range(3):
        join(graph, 12 + 2 * i, 13 + 2 * i)
        join(graph, 18, 12 + 2 * i)
        join(graph, 18, 13 + 2 * i)
        for j in CELLS:
            x = 4 * i + j
            join(graph, x, 12 + 2 * i + j // 2)
            join(graph, x, 12 + 2 * ((i + 1) % 3) + j % 2)
    return graph


def quota_ok(graph):
    return all((a & graph[j]).bit_count() + (a >> j & 1) <= 2
               for i, a in enumerate(graph) for j in range(i))


def parse(line):
    data = tuple(map(int, line.split()))
    ensure(len(data) == 36, "expected twelve rows and six partitions")
    row = data[:12]
    ensure(all(0 < a <= ALL and a.bit_count() == 2 and not a >> i & 1
               for i, a in enumerate(row)), "degree two")
    ensure(all((row[i] >> j & 1) == (row[j] >> i & 1) for i, j in PAIRS), "symmetry")
    graph = support(row)
    ensure(quota_ok(graph), "support quotas")
    parts = tuple(data[i:i + 4] for i in range(12, 36, 4))
    tally = Counter()
    for part in parts:
        ensure(all(0 < b <= ALL and b.bit_count() == 3 for b in part), "triple")
        ensure(part[0] | part[1] | part[2] | part[3] == ALL, "partition")
        for b in part:
            tally.update(combinations([x for x in X if b >> x & 1], 2))
    for i, j in PAIRS:
        q = 2 - (row[i] >> j & 1) - (graph[i] & graph[j]).bit_count()
        ensure(tally[i, j] == q, "cover quota")
    return graph, parts


def squares(graph, part):
    """For each opposition, mark corners with no room for a matched neighbour."""
    for k in (1, 2, 3):
        tight = [0] * 4
        valid = True
        for i, b in enumerate(part):
            for x in X:
                # One if x is in b or in a side cell, zero in the opposite cell.
                cost = (graph[x] & b).bit_count() + 1 - (part[i ^ k] >> x & 1)
                if cost > 2:
                    valid = False
                if cost == 2:
                    tight[i] |= 1 << x
        if valid:
            yield k, tight


def connections(first, second, left, right):
    """All choices for two opposite edges of the four-line complete graph."""
    overlap = [[(a & b).bit_count() for b in second] for a in first]
    for (k, u), (l, v) in product(left, right):
        for m in permutations(CELLS):
            if any((u[i] & second[j]) or (v[j] & first[i]) for i, j in enumerate(m)):
                continue
            # For cells i,j count common corners, the possible matching
            # edge, and the two possible length-two paths through a side.
            if all(overlap[i][j] + (j == m[i]) + (j not in (m[i], m[i ^ k]))
                   + (j not in (m[i], m[i] ^ l)) <= 2 for i, j in product(CELLS, repeat=2)):
                yield k, l, m


def pairings(graph, parts):
    options = [list(squares(graph, part)) for part in parts]
    ensure(all(options), "square test")
    cache = {}

    def rec(rest):
        if not rest:
            yield ()
            return
        a = rest[0]
        for b in rest[1:]:
            if (a, b) not in cache:
                cache[a, b] = list(connections(parts[a], parts[b], options[a], options[b]))
            if cache[a, b]:
                for tail in rec(tuple(i for i in rest[1:] if i != b)):
                    for k, l, m in cache[a, b]:
                        yield ((a, b, k, l, m),) + tail

    yield from rec(tuple(range(6)))


def endpoint_choices(parts, axes, star):
    """Number the two endpoints of a line in three squares incident with it."""
    for dirs in product((0, 1), repeat=3):
        # A binary coordinate groups two adjacent cells at each endpoint.
        sides = [parts[e][0] | parts[e][axes[e][d]] for e, d in zip(star, dirs)]
        for s, t in product((0, 1), repeat=2):
            a, b, c = sides
            if s:
                b ^= ALL
            if t:
                c ^= ALL
            # No corner may have three common neighbours with one endpoint.
            if a & b & c or (a | b | c) != ALL:
                continue
            yield dirs, (0, s, t)


def labelings(parts, matching):
    opposite = {a: k for a, b, k, l, m in matching} | {b: l for a, b, k, l, m in matching}
    axes = {e: [d for d in (1, 2, 3) if d != k] for e, k in opposite.items()}
    pairs = [(a, b) for a, b, k, l, m in matching]

    def extend(i, used, rows):
        if i == 4:
            yield tuple(rows)
            return
        star = stars[i]
        for dirs, signs in options[i]:
            if any(used.get(e) == d for e, d in zip(star, dirs)):
                continue
            incident = [(e, axes[e][d], s) for e, d, s in zip(star, dirs, signs)]
            yield from extend(i + 1, used | dict(zip(star, dirs)), rows + [incident])

    # Each of four stars selects one member of each pair. Two stars have
    # Hamming distance two, hence give all four words of one parity.
    for parity in (0, 1):
        stars = [tuple(pair[bit] for pair, bit in zip(pairs, bits))
                 for bits in product((0, 1), repeat=3) if sum(bits) % 2 == parity]
        options = [list(endpoint_choices(parts, axes, star)) for star in stars]
        if all(options):
            yield from extend(0, {}, [])


def extension(graph, parts, matching, assignment):
    """H, the six squares, and the eight remaining endpoints."""
    adj = graph + [0] * 32

    def cell(e, i):
        return 19 + 4 * e + i

    for e, part in enumerate(parts):
        for i, b in enumerate(part):
            for x in X:
                if b >> x & 1:
                    join(adj, cell(e, i), x)
    for a, b, k, l, m in matching:
        for e, opp in ((a, k), (b, l)):
            for i, j in combinations(CELLS, 2):
                if i ^ j != opp:
                    join(adj, cell(e, i), cell(e, j))
        for i, j in enumerate(m):
            join(adj, cell(a, i), cell(b, j))
    for line, incident in enumerate(assignment):
        p = 43 + 2 * line
        join(adj, 18, p)
        join(adj, 18, p + 1)
        join(adj, p, p + 1)
        for e, side, flip in incident:
            for i in CELLS:
                join(adj, cell(e, i), p + (flip ^ (i not in (0, side))))
    ensure([m.bit_count() for m in adj] == [10] * 12 + [6] * 6 + [14] + [8] * 32,
           "induced degrees")
    return adj


def negative_pivot(graph):
    """Test 4I + adjacency by fraction-free symmetric elimination."""
    n = len(graph)
    a = [[4 if i == j else (graph[i] >> j & 1) for j in range(n)] for i in range(n)]
    previous = 1
    order = 0
    for k in range(n):
        pivot = a[k][k]
        if pivot < 0:
            return order + 1
        if pivot == 0:
            # A zero Schur row can be omitted, leaving the previous divisor.
            ensure(not any(a[k][k + 1:]), "nonzero entry at zero pivot")
            continue
        order += 1
        for i in range(k + 1, n):
            for j in range(i, n):
                num = pivot * a[i][j] - a[k][i] * a[k][j]
                a[i][j], rem = divmod(num, previous)
                ensure(rem == 0, "non-exact division")
        previous = pivot
    raise ValueError("surviving candidate")


def main(stream, on_graph=None):
    seen = set()
    supports = set()
    paired = Counter()
    matched = Counter()
    labels = 0
    pivots = Counter()
    trailer = None
    for line in stream:
        ensure(trailer is None, "data after trailer")
        if line.startswith("END "):
            trailer = tuple(map(int, line.split()[1:]))
            continue
        graph, parts = parse(line)
        key = tuple(graph[:12])
        ensure((key, parts) not in seen, "duplicate cover")
        seen.add((key, parts))
        supports.add(key)
        found = False
        for matching in pairings(graph, parts):
            found = True
            matched[key] += 1
            for assignment in labelings(parts, matching):
                labels += 1
                adj = extension(graph, parts, matching, assignment)
                if quota_ok(adj):
                    pivots[negative_pivot(adj)] += 1
                    if on_graph is not None:
                        on_graph(adj)
        if found:
            paired[key] += 1
    ensure(trailer == (483041, 10544, 10146732, 312, 2696), "missing or incorrect trailer")
    ensure((len(supports), len(seen)) == trailer[-2:], "missing covers")
    print("Labeled supports, orbits, square partitions, supports with a cover, covers:", *trailer)
    for key in sorted(paired):
        print("Corner masks", *[v & ALL for v in key])
        print("  Covers admitting a matching:", paired[key], "matchings:", matched[key])
    print("Endpoint assignments:", labels)
    print("After common-neighbour tests:", sum(pivots.values()))
    print("First negative principal minor by order:", dict(sorted(pivots.items())))
    ensure((sorted(paired.values()), sorted(matched.values())) == ([28, 79], [104, 328]),
           "paired covers or matching count")
    ensure(labels == 1344 and pivots == {44: 44, 45: 32, 46: 92, 47: 24},
           "endpoint or negative-minor count")
    print("No surviving candidate.")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        main(sys.stdin)
    elif len(sys.argv) == 2:
        with open(sys.argv[1], encoding="ascii") as source:
            main(source)
    else:
        raise SystemExit("usage: python -B finish.py [covers.txt]")
