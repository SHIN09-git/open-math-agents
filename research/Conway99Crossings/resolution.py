"""Resolve the pair counts on twelve corners. Python 3.10+, no external packages."""

from collections import Counter
from itertools import combinations

from verify import ensure


def support(k):
    """Corners 0..11, off-centre endpoints 12..17, centre 18."""
    adj = [set() for _ in range(19)]

    def join(u, v):
        ensure(u != v and v not in adj[u], "repeated edge")
        adj[u].add(v)
        adj[v].add(u)

    # Pair i is (i, i+1) modulo three. On line i the inactive endpoint
    # for the successor is 0. For the predecessor it is [i < k].
    def corner(i, a, b):
        return 4 * i + 2 * a + b

    for i in range(3):
        j, prev = (i + 1) % 3, (i + 2) % 3
        join(12 + 2 * i, 13 + 2 * i)
        for a in (0, 1):
            join(18, 12 + 2 * i + a)
            for b in (0, 1):
                x = corner(i, a, b)
                join(x, 12 + 2 * i + a)
                join(x, 12 + 2 * j + b)
            # Exchange the two inactive images at opposite endpoints of i.
            join(corner(i, a, int(j < k)), corner(prev, 0, 1 - a))
        join(corner(i, 1, 0), corner(i, 1, 1))
        b = int(j >= k)
        join(corner(i, 0, b), corner(i, 1, b))

    weight = [1] * 12 + [2] * 6 + [3]
    for i, near in enumerate(adj):
        ensure(sum(weight[j] for j in near) == 3 * weight[i] + 3, "weighted degree")
    return adj


def partitions(adj, need):
    """Return (12-pair mask, admits a square) for every partition."""
    list_index = {p: i for i, p in enumerate(need)}
    blocks = [[] for _ in range(12)]
    corners = set(range(12))
    for tri in combinations(range(12), 3):
        if not all(pair in need for pair in combinations(tri, 2)):
            continue
        # An exterior vertex with these three neighbors in the support
        # must respect the common-neighbor quota with each support vertex.
        if any(len(near.intersection(tri)) + (i in tri) > 2 for i, near in enumerate(adj)):
            continue
        mask = sum(1 << list_index[pair] for pair in combinations(tri, 2))
        blocks[tri[0]].append((set(tri), mask))

    def visit(rest, mask, groups):
        if not rest:
            # The possible pairs of opposite cells are the three perfect
            # matchings. Test the additional common neighbor at a side.
            for opposite in (1, 2, 3):
                if all(len(adj[x] & group) + (x not in group and x not in groups[i ^ opposite])
                       <= 2 - (x in group)
                       for i, group in enumerate(groups) for x in range(12)):
                    yield mask, True
                    return
            yield mask, False
            return
        for tri, more in blocks[min(rest)]:
            if tri <= rest:
                yield from visit(rest - tri, mask | more, groups + [tri])

    yield from visit(corners, 0, [])


def resolve(k):
    adj = support(k)
    need = {p: q for p in combinations(range(12), 2)
            if (q := 2 - (p[0] in adj[p[1]]) - len(adj[p[0]] & adj[p[1]])) > 0}
    ensure(sum(need.values()) == 72, "pair sum")
    for x in range(12):
        ensure(sum(q for p, q in need.items() if x in p) == 12, "corner sum")
    parts = list(partitions(adj, need))
    cover = [0] * len(need)
    one = two = 0
    for i, quota in enumerate(need.values()):
        if quota == 1:
            one |= 1 << i
        else:
            two |= 1 << i
        cover[i] = sum(1 << j for j, (mask, _) in enumerate(parts) if mask >> i & 1)

    # Every partition uses a pair of initial quota one, hence no repeats.
    ensure(all((mask & one) and mask.bit_count() == 12 for mask, _ in parts), "simple classes")
    results = Counter()

    def search(left, twice, available, good):
        if not left:
            ensure(not twice, "uncovered double pair")
            results[good] += 1
            return
        if not available:
            return
        # Choose a pair of residual quota one. A solution uses exactly
        # one remaining partition covering it. These branches are disjoint.
        options = available
        best = options.bit_count() + 1
        scan = left
        while scan:
            i = (scan & -scan).bit_length() - 1
            scan &= scan - 1
            pool = cover[i] & available
            if not pool:
                return
            n = pool.bit_count()
            if n < best:
                best, options = n, pool
        while options:
            j = (options & -options).bit_length() - 1
            options &= options - 1
            mask, ok = parts[j]
            exhausted = mask & left
            nxt = available
            while exhausted:
                i = (exhausted & -exhausted).bit_length() - 1
                exhausted &= exhausted - 1
                nxt &= ~cover[i]
            search(left ^ mask, twice & ~mask, nxt, good + ok)

    search(one, two, (1 << len(parts)) - 1, 0)
    ensure(all(good <= 4 for good in results), "five possible squares")
    return len(parts), sum(ok for _, ok in parts), dict(sorted(results.items()))


def verify_resolutions():
    for k in range(4):
        n, good, hist = resolve(k)
        print(f"k = {k}: {n} partitions, {good} admit a square, resolutions by square count {hist}")


if __name__ == "__main__":
    verify_resolutions()
