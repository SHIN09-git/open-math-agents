"""Check e_p <= 11 given the separate four-line theorem. Python 3.10+, no packages."""

from collections import Counter
from functools import cache, lru_cache
from itertools import combinations, product
import sys

from layers import GROUPS, INTER, description, moment_tables, null_rows, representatives

CELLS = range(4)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def subtract(x, y):
    return tuple(a - b for a, b in zip(x, y))


def sum_of(indices, block):
    return tuple(sum(row[i] for i in indices) for row in zip(*block))


@cache
def internal(degrees):
    """All simple graphs with the specified degrees on four named cells."""
    pairs = tuple(combinations(CELLS, 2))
    ans = []
    for bits in product((False, True), repeat=6):
        adj = [[] for _ in CELLS]
        for (a, b), present in zip(pairs, bits):
            if present:
                adj[a].append(b)
                adj[b].append(a)
        if tuple(map(len, adj)) == degrees:
            ans.append(tuple(map(tuple, adj)))
    return ans


@cache
def matrices(left, right):
    """Return both directions of every bipartite block with these margins."""
    out = []

    def fill(rows, remaining):
        i = len(rows)
        if i == 4:
            if not any(remaining):
                cols = tuple(tuple(k for k in CELLS if j in rows[k]) for j in CELLS)
                out.append((rows, cols))
            return
        for row in combinations([j for j in CELLS if remaining[j]], left[i]):
            fill(rows + (row,), tuple(a - (j in row) for j, a in enumerate(remaining)))
    fill((), right)
    return out


@lru_cache(maxsize=100000)
def supports(target, sets):
    """Which choices can occur in a sum equal to target? Prefix sums, then backtrack."""
    zero = (0,) * len(target)
    if not sets:
        return () if target == zero else None
    prefix = [{zero}]
    for options in sets:
        prefix.append({add(u, v) for u in prefix[-1] for v in options})
    if target not in prefix[-1]:
        return None
    wanted = {target}
    results = []
    for options, prior in zip(reversed(sets), reversed(prefix[:-1])):
        useful, previous = set(), set()
        for t in wanted:
            for choice in options:
                rest = subtract(t, choice)
                if rest in prior:
                    useful.add(choice)
                    previous.add(rest)
        wanted = previous
        results.append(useful)
    return results[::-1]


@cache
def margins(e, h, block):
    if e == h:
        return tuple(2 - x[e] for x in block)
    return tuple(1 - INTER[e][h] - x[h] for x in block)


def quick_checker(basis):
    """Test the eigenvector equations one vertex at a time before coupling blocks."""
    @cache
    def values(block):
        return tuple(tuple(x[j] for j in basis) for x in block)

    @cache
    def choices(e, count, h, other):
        back = margins(h, e, other)
        pool = [k for k in CELLS if back[k]]
        return frozenset(sum_of(q, values(other)) for q in combinations(pool, count))

    @cache
    def extensions(e, h, block, other):
        return tuple(choices(e, count, h, other) for count in margins(e, h, block))

    def test(table):
        for e, block in enumerate(table):
            own = values(block)
            graphs = internal(margins(e, e, block))
            outside = [extensions(e, h, block, b) for h, b in enumerate(table)
                       if e != h and any(margins(e, h, block))]
            for i in CELLS:
                target = tuple(-4 * x for x in own[i])
                sets = []
                for opts in outside:
                    terms = opts[i]
                    if len(terms) == 1:
                        target = subtract(target, next(iter(terms)))
                    else:
                        sets.append(terms)
                graphs = [a for a in graphs
                          if supports(subtract(target, sum_of(a[i], own)), tuple(sets)) is not None]
                if not graphs:
                    return False
        return True
    return test


@lru_cache(maxsize=30000)
def products(block, adj):
    return tuple(sum_of(row, block) for row in adj)


@lru_cache(maxsize=30000)
def contributions(u, v, left, right):
    return {(products(v, a), products(u, b)) for a, b in matrices(left, right)}


def propagate(table, basis):
    """Remove a whole block product if any one of its rows has no completion."""
    values = [tuple(tuple(r[j] for j in basis) for r in block) for block in table]
    domains = {}
    for e in GROUPS:
        domains[e, e] = {(products(values[e], a),) * 2
                         for a in internal(margins(e, e, table[e]))}
        for h in range(e + 1, 21):
            domains[e, h] = contributions(values[e], values[h], margins(e, h, table[e]),
                                           margins(h, e, table[h]))
    return filter_products(values, domains)


def filter_products(values, domains):
    """Iterate the row equations until a contradiction or a fixed point."""
    todo = set(GROUPS)
    while todo:
        e = todo.pop()
        for i in CELLS:
            target = tuple(-4 * x for x in values[e][i])
            terms, where = [], []
            for h in GROUPS:
                pair = min(e, h), max(e, h)
                side = int(h < e)
                options = frozenset(a[side][i] for a in domains[pair])
                if len(options) == 1:
                    target = subtract(target, next(iter(options)))
                else:
                    terms.append(options)
                    where.append((pair, side))
            valid = supports(target, tuple(terms))
            if valid is None:
                return None
            for (pair, side), before, after in zip(where, terms, valid):
                if len(after) < len(before):
                    domains[pair] = {a for a in domains[pair] if a[side][i] in after}
                    todo.update(pair)
    return values, domains


def candidates(table, e, h):
    if e == h:
        return [(a, a) for a in internal(margins(e, e, table[e]))]
    return matrices(margins(e, h, table[e]), margins(h, e, table[h]))


def missing_pair(table, values, domains):
    """Two distinct corners share at most one of the fourteen endpoints."""
    for e in GROUPS:
        possible = set()
        sizes = []
        for h in GROUPS:
            blocks = candidates(table, e, h)
            kept = 0
            for a, b in blocks:
                ab = products(values[h], a), products(values[e], b)
                if (ab if e <= h else ab[::-1]) not in domains[min(e, h), max(e, h)]:
                    continue
                kept += 1
                for i, j in combinations(CELLS, 2):
                    if (h == e and j in a[i]) or set(a[i]).intersection(a[j]):
                        possible.add((i, j))
            sizes.append((len(blocks), kept))
        for pair in combinations(CELLS, 2):
            if pair not in possible:
                i, j = pair
                for h in GROUPS:
                    left = margins(e, h, table[e])
                    right = margins(h, e, table[h])
                    if e == h or (left[i] and left[j] and max(right) >= 2):
                        print("Group", description([h]), "margins", left, right,
                              "matrices before and after", *sizes[h])
                return e, pair
    return None


def record(edges, table):
    # Fixed-width digits sorted by the full rows, independent of the choice of basis.
    key = description(edges).replace(" ", "")
    return key + " " + "".join(str(r[h] + 4) for block in table
                                for r in sorted(block) for h in edges)


def check(dump=False):
    totals = Counter()
    by_size = Counter()
    for edges in representatives():
        by_size[21 - len(edges)] += 1
        basis, rows = null_rows(edges)
        quick = quick_checker(basis)
        c = Counter()
        for table in moment_tables(edges, basis, rows, c):
            if dump:
                print("T", record(edges, table))
            if not quick(table):
                continue
            c["vertex"] += 1
            reduced = propagate(table, basis)
            if reduced is None:
                continue
            c["blocks"] += 1
            witness = missing_pair(table, *reduced)
            if witness is None:
                raise ValueError(f"Surviving table for {edges}: {table}")
            print("No possible edge or common corner:", description([witness[0]]), witness[1])
            print("Final rows on basis", description(basis))
            for e, block in enumerate(reduced[0]):
                print(description([e]), *block)
            print("Final table:", record(edges, table))
        if c["tables"]:
            print("F", description(edges), dict(c), flush=True)
        totals.update(c)
        margins.cache_clear()
    print("Graphs by grid count:", dict(sorted(by_size.items())))
    print("Filtering totals:", dict(totals))
    if by_size != {12: 30, 13: 10, 14: 3, 15: 1} or totals != {
            "first": 83, "gram": 43, "tables": 30670, "vertex": 498, "blocks": 1}:
        raise ValueError("check the census")
    print("No point lies in twelve or more grids.")


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--tables"]):
        raise SystemExit("usage: python3 -B check.py [--tables]")
    check(bool(sys.argv[1:]))
