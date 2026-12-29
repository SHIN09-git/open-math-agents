"""An eleven-grid point has a line on six grids. See eleven.md. Python 3.10+."""

from collections import Counter
from functools import cache
from itertools import combinations, product
import sys

from check import (CELLS, candidates, filter_products, margins, products, propagate,
                   quick_checker, record, sum_of, supports)
from layers import GROUPS, PAIRS, description, moment_tables, null_rows, representatives

LINES = range(7)
ON = tuple(tuple(e for e in GROUPS if i in PAIRS[e]) for i in LINES)
PICKS = tuple(frozenset(t) for t in combinations(CELLS, 2))


def restore(table, values, domains):
    """Lift the product classes back to individual matrices."""
    return {(e, h): {(a, b) for a, b in candidates(table, e, h)
                     if (products(values[h], a), products(values[e], b)) in allowed}
            for (e, h), allowed in domains.items()}


@cache
def counts(adj, pick):
    return tuple(len(pick.intersection(row)) for row in adj)


def links(e, i, blocks):
    """Counts from each of four corners to the two selected corners in a group."""
    out = []
    for h in ON[i]:
        key = min(e, h), max(e, h)
        side = int(h < e)
        out.append({p: {ab: counts(ab[side], p) for ab in blocks[key]} for p in PICKS})
    return out


def signatures(row):
    return [{p: frozenset(d.values()) for p, d in opt.items()} for opt in row]


def test(e, i, signs, picks):
    target = (2 - int(i in PAIRS[e]),) * 4
    return supports(target, tuple(opt[picks[h]] for opt, h in zip(signs, ON[i])))


def directions(i, values, blocks):
    # Orient the two endpoints so that the chosen one sees corner zero
    # in the first of its six groups.
    start = [p for p in PICKS if 0 in p]
    sums = [{p: sum_of(p, values[h]) for p in PICKS} for h in ON[i]]
    options = []
    for picks in product(start, *([PICKS] * 5)):
        if not any(map(sum, zip(*(d[p] for d, p in zip(sums, picks))))):
            options.append(dict(zip(ON[i], picks)))
    for e in GROUPS:
        signs = signatures(links(e, i, blocks))
        options = [q for q in options if test(e, i, signs, q) is not None]
        if not options:
            break
    return options


def split(pick):
    """An unordered 2+2 partition, named by the side containing corner zero."""
    return pick if 0 in pick else frozenset(CELLS) - pick


def compatible(options):
    changed = True
    while changed:
        changed = False
        for e, (a, b) in enumerate(PAIRS):
            for i, j in ((a, b), (b, a)):
                used = {split(q[e]) for q in options[j]}
                if len(used) > 1:
                    continue
                keep = [q for q in options[i] if split(q[e]) not in used]
                if not keep:
                    return False
                if len(keep) < len(options[i]):
                    changed = True
                    options[i] = keep
    return True


def restrict(i, options, blocks):
    """Keep a matrix only if some choice of the endpoint can use it."""
    for e in GROUPS:
        row = links(e, i, blocks)
        signs = signatures(row)
        keep = [set() for _ in ON[i]]
        for q in options:
            ok = test(e, i, signs, q)
            if ok is None:
                continue
            for h, d, valid, out in zip(ON[i], row, ok, keep):
                out.update(ab for ab, v in d[q[h]].items() if v in valid)
        for h, allowed in zip(ON[i], keep):
            if not allowed:
                return False
            blocks[min(e, h), max(e, h)] = allowed
    return True


def obstruction(table, values, domains):
    blocks = restore(table, values, domains)
    options = []
    for i in LINES:
        options.append(directions(i, values, blocks))
        if not options[-1]:
            return "endpoint"
    if not compatible(options):
        return "split"
    print("Compatible endpoint choices:", *map(len, options))
    for i in sorted(LINES, key=lambda i: len(options[i])):
        if not restrict(i, options[i], blocks):
            return "matrices"
    reduced = {(e, h): {(products(values[h], a), products(values[e], b))
                        for a, b in choices}
               for (e, h), choices in blocks.items()}
    if filter_products(values, reduced) is None:
        return "recheck"
    raise ValueError(f"Surviving table: {table}")


def check(dump=False):
    totals = Counter()
    graphs = 0
    for edges in representatives(eleven=True):
        graphs += 1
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
            if dump:
                print("B", record(edges, table))
            c[obstruction(table, *reduced)] += 1
        if c["tables"]:
            print("F", description(edges), dict(c), flush=True)
        totals.update(c)
        margins.cache_clear()
    print("Eleven grids, no line on six grids:", graphs, "graphs")
    print("Filtering totals:", dict(totals))
    if graphs != 49 or totals != {"first": 436, "gram": 94, "tables": 140388,
                                 "vertex": 3378, "blocks": 38, "endpoint": 36, "recheck": 2}:
        raise ValueError("check the census")
    print("Every point on eleven grids has a line on six grids.")


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--tables"]):
        raise SystemExit("usage: python3 -B eleven.py [--tables]")
    check(bool(sys.argv[1:]))
