"""Enumerate the corner values forced by a dense point graph. Standard Python 3.10+."""

from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product

PAIRS = tuple(combinations(range(7), 2))
GROUPS = range(21)
INTER = tuple(tuple(len(set(a) & set(b)) for b in PAIRS) for a in PAIRS)
FOURS = tuple(tuple(PAIRS.index(e) for e in combinations(q, 2))
              for q in combinations(range(7), 4))
PROFILES = {(2, 2, 2, 2), (1, 1, 2, 2), (1, 1, 1, 1), (0, 1, 1, 2)}


def representatives(*, eleven=False, ten=False):
    """One copy of each F. For ten or eleven grids, require no isolated label in F."""
    seen = set()
    for size in ((11,) if ten else (10,) if eleven else range(10)):
        for edges in combinations(GROUPS, size):
            deg = [0] * 7
            for j in edges:
                a, b = PAIRS[j]
                deg[a] += 1
                deg[b] += 1
            if (eleven or ten) and 0 in deg:
                continue
            if 1 in deg or deg != sorted(deg) or edges in seen:
                continue
            if any(all(t not in edges for t in quad) for quad in FOURS):
                continue  # The four-line theorem, proved separately in ../clique.
            classes = [permutations(i for i in range(7) if deg[i] == d)
                       for d in sorted(set(deg))]
            for parts in product(*classes):
                lab = sum(parts, ())
                perm = [tuple(sorted((lab[i], lab[j]))) for i, j in PAIRS]
                seen.add(tuple(sorted(PAIRS.index(perm[j]) for j in edges)))
            yield edges


def null_rows(edges):
    """Integer solutions of the seven line-sum equations in the box [-4,2]."""
    a = [[Fraction(int(i in PAIRS[j])) for j in edges] for i in range(7)]
    pivots = []
    for j in range(len(edges)):
        q = len(pivots)
        s = next((i for i in range(q, 7) if a[i][j]), None)
        if s is None:
            continue
        a[s], a[q] = a[q], a[s]
        a[q] = [x / a[q][j] for x in a[q]]
        for i in range(7):
            if i != q and a[i][j]:
                a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[q])]
        pivots.append(j)

    free = [j for j in range(len(edges)) if j not in pivots]
    basis = tuple(edges[j] for j in free)
    rows = []
    for choice in product(range(-4, 3), repeat=len(free)):
        r = [0] * 21
        for j, value in zip(basis, choice):
            r[j] = value
        for j, equation in zip(pivots, a):
            t = -sum(equation[k] * r[edges[k]] for k in free)
            if int(t) != t or not -4 <= t <= 2:
                break
            r[edges[j]] = int(t)
        else:
            rows.append(tuple(r))
    return basis, rows


def admissible(row, group, edges):
    for f in edges:
        x = row[f]
        if group == f:
            if x < 0:
                return False
        elif INTER[group][f]:
            if x > 0 or (group not in edges and x != 0):
                return False
        elif not -3 <= x <= 1:
            return False
    return True


def totals(rows):
    return tuple(map(sum, zip(*rows)))


def options(edges, basis, rows, permit=None):
    """Index the unordered four rows at each group by first and second moments."""
    coords = tuple(combinations_with_replacement(basis, 2))
    squares = {r: tuple(r[i] * r[j] for i, j in coords) for r in rows}
    tables = []
    for e in GROUPS:
        admiss = [r for r in rows if admissible(r, e, edges)]
        index = defaultdict(lambda: defaultdict(list))
        for block in combinations_with_replacement(admiss, 4):
            if e in edges and tuple(sorted(r[e] for r in block)) not in PROFILES:
                continue
            if permit is not None and not permit(e, block):
                continue
            sums = totals(block)
            if e not in edges and any(sums):
                continue
            first = tuple(sums[j] for j in basis)
            second = totals(squares[r] for r in block)
            index[first][second].append(block)
        if not index:
            return None
        tables.append(index)
    return tables


def complete(indices, target):
    """All ways to split the required second moments across 21 groups."""
    order = sorted(GROUPS, key=lambda i: len(indices[i]))
    low = [None] * 21 + [(0,) * len(target)]
    high = low.copy()
    for j in reversed(GROUPS):
        columns = tuple(zip(*indices[order[j]]))
        low[j] = tuple(a + min(c) for a, c in zip(low[j+1], columns))
        high[j] = tuple(a + max(c) for a, c in zip(high[j+1], columns))

    @cache
    def steps(j, need):
        if any(not a <= x <= b for a, x, b in zip(low[j], need, high[j])):
            return ()
        if j == 21:
            return ((),)
        out = []
        for moment, blocks in indices[order[j]].items():
            rest = tuple(x - y for x, y in zip(need, moment))
            if steps(j + 1, rest):
                out.append((rest, blocks))
        return out

    chosen = [None] * 21

    def visit(j, need):
        if j == 21:
            yield tuple(chosen)
            return
        for rest, blocks in steps(j, need):
            for block in blocks:
                chosen[order[j]] = block
                yield from visit(j + 1, rest)

    if steps(0, target):
        yield from visit(0, target)
    steps.cache_clear()


def moment_tables(edges, basis, rows, counts, *, permit=None, combine=complete):
    tables = options(edges, basis, rows, permit)
    if tables is None:
        return

    def choose(first):
        j = len(first)
        if j < len(basis):
            for row in tables[basis[j]]:
                if all(row[i] == first[i][j] for i in range(j)):
                    yield from choose(first + [row])
            return
        # The basis columns determine every row. Thus specifying a sum on
        # these columns determines its entire 21-entry vector.
        whole = []
        for f, t in zip(basis, first):
            example = next(iter(tables[f][t].values()))[0]
            whole.append(totals(example))
        indices = []
        for e in GROUPS:
            need = tuple(row[e] for row in whole)
            if need not in tables[e]:
                return
            indices.append(tables[e][need])
        counts["first"] += 1
        target = tuple(7 * first[a][b] for a, b in
                       combinations_with_replacement(range(j), 2))
        found = False
        for table in combine(indices, target):
            if not found:
                counts["gram"] += 1
                found = True
            counts["tables"] += 1
            yield table
    yield from choose([])


def description(edges):
    return " ".join(f"{PAIRS[j][0]}{PAIRS[j][1]}" for j in edges)
