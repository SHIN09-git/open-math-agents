"""Ten grids at a point with no red line through it. See ten.md. Python 3.10+."""

from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import sys

from check import margins, propagate, record
from layers import (GROUPS, INTER, PAIRS, description, null_rows, options,
                    representatives, totals)


def prepare(edges):
    basis, rows = null_rows(edges)
    raw = options(edges, basis, rows)
    if not raw:
        return basis, None
    # Use all 21 entries of a first moment as its key. The free columns
    # determine the rest by the seven line equations.
    domains = []
    for choices in raw:
        d = {}
        for moments in choices.values():
            example = next(iter(moments.values()))[0]
            d[totals(example)] = moments
        domains.append(d)
    return basis, domains


def symmetric(edges, domains):
    """Fill the symmetric matrix by testing equality at its intersections."""
    chosen = {}
    order = sorted(edges, key=lambda h: len(domains[h]))

    def visit(available):
        if not available:
            yield chosen
            return
        e = min(available, key=lambda h: len(available[h]))
        for row in available[e]:
            rest = {}
            for h, candidates in available.items():
                if h == e:
                    continue
                rest[h] = [u for u in candidates if u[e] == row[h]]
                if not rest[h]:
                    break
            else:
                chosen[e] = row
                yield from visit(rest)
                del chosen[e]

    yield from visit({e: list(domains[e]) for e in order})


def encode(v, bits):
    word = 0
    for x in v:
        word = (word << bits)+x
    return word


def contributions(edges, domains):
    coords = list(combinations_with_replacement(edges, 2))

    @lru_cache(maxsize=5000)
    def describe(h, first):
        group = []
        for blocks in domains[h][first].values():
            example = blocks[0]
            v = tuple(sum(row[i]*row[j] for row in example) for i, j in coords)
            group.append((v, blocks))
        choices = [(encode(v, 13), blocks) for v, blocks in group]
        columns = tuple(zip(*(v for v, _ in group)))
        return choices, encode(map(min, columns), 13), encode(map(max, columns), 13)
    return describe


def tables(edges, domains, gram, describe):
    """All second moments, using guard bits for simultaneous range tests."""
    coords = list(combinations_with_replacement(edges, 2))
    # Even 21 blocks of four products bounded by 16 use at most 1344.
    # The remaining target and its difference from a bound are within 4095.
    guard = encode([4096]*len(coords), 13)
    target = encode([7*gram[i][j] for i, j in coords], 13)
    lists = [domains[h][gram.get(h, (0,)*21)] for h in GROUPS]
    order = sorted(GROUPS, key=lambda h: len(lists[h]))
    choices = [None]*21
    low = high = guard
    for h in reversed(order):
        options, lo, hi = describe(h, gram.get(h, (0,)*21))
        choices[h] = options, low, high
        low += lo
        high += hi
    if (guard & (2*guard+target-low) & (high-target)) != guard:
        return

    @lru_cache(maxsize=50000)
    def steps(j, need):
        if j == 21:
            return ((),) if not need else ()
        opts, lower, upper = choices[order[j]]
        result = []
        for v, blocks in opts:
            r = need-v
            if guard & (2*guard+r-lower) & (upper-r) != guard:
                continue
            if steps(j+1, r):
                result.append((r, blocks))
        return result

    table = [None]*21

    def fill(j, need):
        if j == 21:
            yield tuple(table)
            return
        for r, blocks in steps(j, need):
            for b in blocks:
                table[order[j]] = b
                yield from fill(j+1, r)

    yield from fill(0, target)
    steps.cache_clear()


def vertex_test(basis):
    # A sum at a corner uses only twelve neighbours. A coordinate of
    # that sum plus four times the corner value has magnitude at most 64.
    @lru_cache(maxsize=None)
    def scalar(row):
        return encode((row[i] for i in basis), 8)

    @lru_cache(maxsize=40000)
    def choices(e, h, block, n, omit):
        allowed = [scalar(row) for i, (row, v) in enumerate(zip(block, margins(h, e, block)))
                   if v > 0 and i != omit]
        return tuple(sorted(set(map(sum, combinations(allowed, n)))))

    @lru_cache(maxsize=20000)
    def possible(target, terms):
        a, b = {0}, {target}
        for values in sorted(terms, key=len):
            if len(a) <= len(b):
                a = {x+y for x in a for y in values}
            else:
                b = {x-y for x in b for y in values}
        return not a.isdisjoint(b)

    @lru_cache(maxsize=50000)
    def needs(e, row):
        return [(h, n) for h in GROUPS
                if (n := (2 if e == h else 1-INTER[e][h])-row[h])]

    order = list(GROUPS)

    def test(table):
        for j, e in enumerate(order):
            for i, row in enumerate(table[e]):
                target = -4*scalar(row)
                terms = []
                for h, n in needs(e, row):
                    values = choices(e, h, table[h], n, i if e == h else -1)
                    if len(values) == 1:
                        target -= values[0]
                    else:
                        terms.append(values)
                if not possible(target, tuple(terms)):
                    # Try the last obstruction first on the next table.
                    order[0], order[j] = e, order[0]
                    return False
        return True

    return test


def examine(edges, deep, dump):
    c = Counter()
    basis, domains = prepare(edges)
    if not domains:
        return c
    describe = contributions(edges, domains)
    test = vertex_test(basis)
    for gram in symmetric(edges, domains):
        c["first"] += 1
        if not deep:
            continue
        before = c["tables"]
        for table in tables(edges, domains, gram, describe):
            c["tables"] += 1
            if dump:
                print("T", record(edges, table))
            if not test(table):
                continue
            c["vertex"] += 1
            if dump:
                print("V", record(edges, table))
            if propagate(table, basis) is not None:
                raise ValueError(f"Surviving table for {edges}: {table}")
        if c["tables"] != before:
            c["gram"] += 1
    margins.cache_clear()
    return c


def check(dump=False):
    words = Path(__file__).with_name("ten.txt").read_text(encoding="ascii").split()
    if words != sorted(set(words)):
        raise ValueError("expect a sorted list with no duplicate")
    pending = set(words)
    counts = Counter()
    for edges in representatives(ten=True):
        counts["graphs"] += 1
        key = description(edges).replace(" ", "")
        deep = key in pending
        pending.discard(key)
        c = examine(edges, deep, dump)
        counts.update(c)
        excluded = deep or not c["first"]
        if excluded:
            counts["excluded"] += 1
        degrees = [sum(i in PAIRS[e] for e in edges) for i in range(7)]
        if max(degrees) == 6:
            counts["isolates"] += 1
            if not excluded:
                raise ValueError(f"Isolated vertex of the point graph: {key}")
        if deep:
            counts["selected"] += 1
            counts["selected_first"] += c["first"]
            print("F", key, c["first"], c["gram"], c["tables"], c["vertex"], flush=True)
        else:
            print("F", key, c["first"], flush=True)
    print("Ten-grid census:", dict(counts))
    if pending or counts != {
            "graphs": 75, "first": 69509, "isolates": 5, "selected": 17,
            "selected_first": 8731, "gram": 414, "tables": 2113840,
            "vertex": 652, "excluded": 30}:
        raise ValueError("check the ten-grid census")
    print("No isolated vertex at a ten-grid point without a red line.")


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--tables"]):
        raise SystemExit("usage: python3 -B ten.py [--tables]")
    check(bool(sys.argv[1:]))
