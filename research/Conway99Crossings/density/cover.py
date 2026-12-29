"""Pointwise coverage by non-transverse lines of degree at most two. Python 3.10+."""

from collections import Counter, defaultdict
from functools import cache, lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial
import sys

from check import margins, propagate
from layers import (FOURS, GROUPS, PAIRS, PROFILES, admissible, description, null_rows,
                    totals)
from ten import encode, symmetric, vertex_test


def edge(a, b):
    return PAIRS.index((min(a, b), max(a, b)))


def census():
    """Sort D by degree, then minimize its edge list within equal-degree classes."""
    seen = set()
    for size in range(9, 12):
        for graph in combinations(GROUPS, size):
            if graph in seen:
                continue
            deg = [0]*7
            for e in graph:
                for a in PAIRS[e]:
                    deg[a] += 1
            if deg != sorted(deg) or 5 in deg or (size == 11 and 6 not in deg):
                continue
            if any(e not in graph and deg[j] <= 2 for e, (i, j) in enumerate(PAIRS)):
                continue  # Low labels must be a clique.
            if any(all(e in graph for e in quad) for quad in FOURS):
                continue
            if deg[0] > 2:
                raise ValueError("missing low label")
            classes = [permutations(i for i in range(7) if deg[i] == d)
                       for d in sorted(set(deg))]
            sym = []
            n = 0
            for parts in product(*classes):
                lab = sum(parts, ())
                image = tuple(edge(lab[i], lab[j]) for i, j in PAIRS)
                g = tuple(sorted(image[e] for e in graph))
                seen.add(g)
                if g == graph:
                    n += 1
                    if lab[0] == 0:
                        sym.append((lab, image))
            yield deg, tuple(e for e in GROUPS if e not in graph), sym, factorial(7)//n


def transverse(deg, edges, h, r):
    i, j = PAIRS[h]
    for t, d in enumerate(deg):
        if d > 2:
            break
        if t in (i, j):
            if h in edges and r[h] != 1:
                return False
        else:
            if any(r[f] < -1 for f in edges if t in PAIRS[f]):
                return False
            if h in edges and -r[edge(t, i)]-r[edge(t, j)] > r[h]:
                return False
    return True


@cache
def internal(data):
    """Try actual internal graphs. Cells 0,1,2,3 have two binary coordinates."""
    count = 4-sum(v[0] for v in data)//2
    possible = set()
    for es in combinations(combinations(range(4), 2), count):
        directions = [a ^ b for a, b in es]
        if 3 in directions and any(x != 3 for x in directions):
            continue
        incident = [[a ^ b for a, b in es if x in (a, b)] for x in range(4)]
        for perm in permutations(data):
            for nbr, (own, to_i, to_j) in zip(incident, perm):
                if len(nbr) != 2-own:
                    break
                if to_i and any(direction & 2 for direction in nbr):
                    break
                if to_j and any(direction & 1 for direction in nbr):
                    break
            else:
                possible.add((directions.count(1), directions.count(2)))
                break
    return possible


def prepare(deg, edges, basis, rows):
    inner = {e for e in edges if all(deg[i] >= 3 for i in PAIRS[e])}
    b = [sum(i in PAIRS[e] for e in inner) for i in range(7)]
    sides = [[2] if n == 1 else [0, 1, 2] if n == 2 else [-1] for n in b]
    domains = []
    coords = tuple(combinations_with_replacement(basis, 2))
    squares = {r: tuple(r[i]*r[j] for i, j in coords) for r in rows}
    for h in GROUPS:
        i, j = PAIRS[h]
        allowed = [r for r in rows if admissible(r, h, edges) and transverse(deg, edges, h, r)]
        domain = defaultdict(lambda: defaultdict(lambda: defaultdict(list)))
        for block in combinations_with_replacement(allowed, 4):
            if h in edges and tuple(sorted(r[h] for r in block)) not in PROFILES:
                continue
            first = totals(block)
            if h not in edges and any(first):
                continue
            choices = domain[first]  # Count first moments before testing the sides.
            if h in inner:
                u, v = edge(0, i), edge(0, j)
                data = tuple(sorted((r[h], r[u] < 0, r[v] < 0) for r in block))
                matches = {(x if b[i] <= 2 else -1, y if b[j] <= 2 else -1)
                           for x, y in internal(data)}
            else:
                matches = {None}
            moment = totals(squares[r] for r in block)
            for pair in matches:
                choices[pair][moment].append(block)
        if not domain:
            return None
        domains.append(domain)
    return domains, sides, inner


def cases(edges, sym, prepared, counts):
    domains, sides, inner = prepared
    ij = tuple(combinations_with_replacement(edges, 2))
    for gram in symmetric(edges, domains):
        counts["first"] += 1
        key = tuple(gram[i][j] for i, j in ij)
        stab = []
        for lab, pi in sym:
            permuted = tuple(gram[pi[i]][pi[j]] for i, j in ij)
            if permuted < key:
                break
            if permuted == key:
                stab.append(lab)
        else:
            for side in product(*sides):
                if any(tuple(side[i] for i in lab) < side for lab in stab):
                    continue
                blocks = []
                for h in GROUPS:
                    i, j = PAIRS[h]
                    pair = (side[i], side[j]) if h in inner else None
                    group = domains[h][gram.get(h, (0,)*21)].get(pair)
                    if not group:
                        break
                    blocks.append(group)
                else:
                    yield gram, side, blocks


def searcher(edges):
    """Represent moment matrices, including the tests on sums and differences."""
    ij = tuple(combinations_with_replacement(edges, 2))
    pos = {pair: k for k, pair in enumerate(ij)}
    forms = [(pos[i, i], pos[j, j], pos[i, j]) for i, j in combinations(edges, 2)]
    guard = encode([8192]*(len(ij)+2*len(forms)), 14)

    def extend(v):
        out = list(v)
        for i, j, k in forms:
            out.extend((v[i]+v[j]+2*v[k], v[i]+v[j]-2*v[k]))
        return out

    @lru_cache(maxsize=40000)
    def contribution(block):
        v = extend([sum(r[i]*r[j] for r in block) for i, j in ij])
        return encode(v, 14), v

    def bounds(options):
        columns = tuple(zip(*(v for _, v, _ in options)))
        return encode(map(min, columns), 14), encode(map(max, columns), 14)

    def tables(gram, groups):
        target = encode(extend([7*gram[i][j] for i, j in ij]), 14)
        lists = [[(*contribution(blocks[0]), blocks) for blocks in group.values()]
                 for group in groups]
        ranges = list(map(bounds, lists))
        while True:
            lo, hi = map(sum, zip(*ranges))
            if guard & (guard+target-lo) & (guard+hi-target) != guard:
                return
            changed = False
            for h, options in enumerate(lists):
                if len(options) == 1:
                    continue
                a, b = ranges[h]
                upper, lower = guard+target-lo+a, guard+hi-target-b
                kept = [p for p in options if guard & (upper-p[0]) & (lower+p[0]) == guard]
                if not kept:
                    return
                if len(kept) < len(options):
                    lists[h] = kept
                    ranges[h] = bounds(kept)
                    changed = True
            if not changed:
                break

        order = sorted(GROUPS, key=lambda h: len(lists[h]))
        tests = [None]*21
        left = right = guard
        for j in reversed(GROUPS):
            h = order[j]
            tests[j] = [(v, blocks, left, right) for v, _, blocks in lists[h]]
            a, b = ranges[h]
            left -= a
            right += b

        @lru_cache(maxsize=400000)
        def ways(j, need):
            if j == 21:
                return ((),) if not need else ()
            result = []
            for v, blocks, left, right in tests[j]:
                rest = need-v
                if guard & (left+rest) & (right-rest) != guard:
                    continue
                if ways(j+1, rest):
                    result.append((rest, blocks))
            return result

        table = [None]*21

        def expand(j, need):
            if j == 21:
                yield tuple(table)
                return
            for rest, blocks in ways(j, need):
                for block in blocks:
                    table[order[j]] = block
                    yield from expand(j+1, rest)

        yield from expand(0, target)
        ways.cache_clear()

    return tables


def examine(deg, edges, sym, key, dump):
    basis, rows = null_rows(edges)
    prepared = prepare(deg, edges, basis, rows)
    counts = Counter()
    if not prepared:
        return counts
    test = vertex_test(basis)
    tables = searcher(edges)

    @cache
    def digits(block):
        return "".join(str(4+r[e]) for r in sorted(block) for e in edges)

    for gram, side, groups in cases(edges, sym, prepared, counts):
        before = counts["tables"]
        for table in tables(gram, groups):
            counts["tables"] += 1
            if dump:
                data = "".join(str(1+n) for n in side)+" "+"".join(map(digits, table))
                print("T", key, data)
            if not test(table):
                continue
            counts["vertex"] += 1
            if dump:
                print("V", key, data)
            if propagate(table, basis) is not None:
                raise ValueError(f"Surviving table for {edges}: {side} {table}")
        if counts["tables"] != before:
            counts["second"] += 1
    margins.cache_clear()
    return counts


def check(dump):
    total = Counter()
    for deg, edges, sym, labelled in census():
        total[sum(deg)//2] += 1
        total["labelled"] += labelled
        key = description(edges).replace(" ", "")
        c = examine(deg, edges, sym, key, dump)
        total.update(c)
        print("F", key, c["first"], c["second"], c["tables"], c["vertex"], flush=True)
    print("Cover census:", dict(total))
    if total != {9: 4, 10: 17, 11: 2, "labelled": 33019, "first": 2619,
                 "second": 155, "tables": 2962080, "vertex": 1331}:
        raise ValueError("check the cover census")
    print("Every point belongs to a non-transverse line of degree at most two.")


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--tables"]):
        raise SystemExit("usage: python3 -B cover.py [--tables]")
    check(bool(sys.argv[1:]))
