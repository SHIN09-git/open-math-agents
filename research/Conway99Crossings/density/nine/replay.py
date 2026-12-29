"""Replay the surviving corner tables with tuple-valued Python matrices."""

from functools import cache, lru_cache
from itertools import combinations_with_replacement, permutations

from first import code, orbit
from check import candidates, filter_products, products, propagate
from layers import GROUPS, INTER, PAIRS, PROFILES, admissible, null_rows, totals


@cache
def structure(tag):
    edges = tuple(PAIRS.index((int(tag[j]), int(tag[j+1]))) for j in range(0, len(tag), 2))
    if len(edges) != 11 or tuple(sorted(set(edges))) != edges:
        raise ValueError("bad edge list")
    basis, rows = null_rows(edges)
    lookup = {"".join(str(row[e]+4) for e in edges): row for row in rows}
    return edges, basis, lookup


def decode(tag, weight, text):
    edges, basis, rows = structure(tag)
    n = len(edges)
    if len(text) != 84*n:
        raise ValueError("table length")
    table = tuple(tuple(rows[text[i:i+n]] for i in range(4*n*e, 4*n*(e+1), n))
                  for e in GROUPS)
    gram = tuple(totals(block) for block in table)
    for e, block in enumerate(table):
        if block != tuple(sorted(block)) or not all(admissible(r, e, edges) for r in block):
            raise ValueError("invalid block")
        if e in edges:
            if tuple(sorted(r[e] for r in block)) not in PROFILES:
                raise ValueError("internal degrees")
        elif any(gram[e]):
            raise ValueError("grid group")
    for i, j in combinations_with_replacement(edges, 2):
        if gram[i][j] != gram[j][i]:
            raise ValueError("asymmetric first moment")
        if sum(r[i]*r[j] for block in table for r in block) != 7*gram[i][j]:
            raise ValueError("outer product")
    names = orbit(edges, gram)
    key = code(edges, gram)
    if len(names) != weight or key != min(names):
        raise ValueError("wrong orbit")
    return table, basis, key


@cache
def masks(matrix):
    return tuple(sum(1 << i for i in row) for row in matrix)


def link(i, j):
    return (i, j) if i <= j else (j, i)


def tighten(values, blocks):
    # Recompute all block products from the actual sets. Never restore
    # a matrix removed by a previous common-neighbour equation.
    contributions = {}
    for (i, j), pairs in blocks.items():
        contributions[i, j] = {(products(values[j], a), products(values[i], b))
                               for a, b in pairs}
    if filter_products(values, contributions) is None:
        return False
    for (i, j), allowed in contributions.items():
        blocks[i, j] = tuple((a, b) for a, b in blocks[i, j]
                             if (products(values[j], a), products(values[i], b)) in allowed)
        if not blocks[i, j]:
            return False
    return True


@lru_cache(maxsize=32000)
def row_choices(domain, side, x):
    return tuple(sorted({masks(pair[side])[x] for pair in domain}))


@lru_cache(maxsize=50000)
def vector(mask, right, direct, skip):
    return tuple((mask & m).bit_count()+int(direct >= 0 and bool(m & (1 << direct)))
                 for j, m in enumerate(right) if j != skip)


@lru_cache(maxsize=18000)
def contributions(rows, domain, side, direct, skip):
    out = {}
    for index, a in enumerate(domain):
        right = masks(a[side])
        choices = rows if skip < 0 else (right[skip],)
        for row in choices:
            v = vector(row, right, direct, skip)
            if max(v) > 2:
                continue
            if v not in out:
                out[v] = (set(), set())
            out[v][0].add(row)
            out[v][1].add(index)
    return out, tuple(sorted(out))


TARGETS = (frozenset([(2, 2, 2, 2)]),
           frozenset(permutations((1, 1, 2, 2))),
           frozenset(permutations((1, 1, 2))))


@lru_cache(maxsize=32000)
def supports(targets, choices):
    """Recursive residuals, with a cut as soon as any component is negative."""
    if not choices:
        return () if any(not any(row) for row in targets) else None
    first, rest = choices[0], choices[1:]
    valid = [set() for _ in choices]
    for v in first:
        remaining = frozenset(tuple(a-b for a, b in zip(x, v)) for x in targets
                              if all(a >= b for a, b in zip(x, v)))
        if not remaining:
            continue
        result = supports(remaining, rest)
        if result is not None:
            valid[0].add(v)
            for j, used in enumerate(result, 1):
                valid[j].update(used)
    return tuple(map(frozenset, valid)) if valid[0] else None


def project(blocks, e, x, h, groups):
    terms = []
    for f in groups:
        left, right = link(e, f), link(h, f)
        rows = row_choices(blocks[left], int(e > f), x)
        if rows == (0,) and e != f:
            continue
        options, keys = contributions(rows, blocks[right], int(h > f),
                                      x if f == e else -1, x if e == h else -1)
        if not keys:
            return False
        if len(keys) == 1 and not any(keys[0]):
            continue
        terms.append((keys, options, left, int(e > f), right, blocks[right]))
    terms.sort(key=lambda t: len(t[0]))
    result = supports(TARGETS[INTER[e][h]], tuple(t[0] for t in terms))
    if result is None:
        return False
    for good, (_, opts, left, side, right, original) in zip(result, terms):
        rows, matrices = set(), set()
        for v in good:
            rows.update(opts[v][0])
            matrices.update(original[k] for k in opts[v][1])
        blocks[right] = tuple(pair for pair in blocks[right] if pair in matrices)
        blocks[left] = tuple(pair for pair in blocks[left] if masks(pair[side])[x] in rows)
        if not blocks[right] or not blocks[left]:
            return False
    return True


def contradiction(values, blocks, groups):
    """Reduce a private dictionary of immutable domains using (3) and (4)."""
    while True:
        if not tighten(values, blocks):
            return True
        size = sum(map(len, blocks.values()))
        for e, h, common in groups:
            for x in range(4):
                if not project(blocks, e, x, h, common):
                    return True
        if size == sum(map(len, blocks.values())):
            return False


def survivors(values, blocks, groups, key):
    """A failed fixed choice cannot occur in any completion of the parent."""
    return tuple(m for m in blocks[key]
                 if not contradiction(values, {**blocks, key: (m,)}, groups))


def prepare(table, basis):
    result = propagate(table, basis)
    if result is None:
        raise ValueError("unexpected rejection by block equations")
    values, domains = result
    blocks = {(e, h): tuple((a, b) for a, b in candidates(table, e, h)
                            if (products(values[h], a), products(values[e], b)) in allowed)
              for (e, h), allowed in domains.items()}
    nonempty = {key for key, dom in blocks.items() if any(dom[0][0])}
    groups = [(e, h, tuple(f for f in GROUPS if link(h, f) in nonempty
                            and (f == e or link(e, f) in nonempty)))
              for h in GROUPS for e in GROUPS]
    groups.sort(key=lambda t: (t[0] != t[1], len(t[2])))
    return values, blocks, groups


def replay(table, basis):
    values, blocks, groups = prepare(table, basis)
    if contradiction(values, blocks, groups):
        return
    # Match finish.cpp's size order and its tie-break by column, then row.
    small = sorted((len(dom), h, e) for (e, h), dom in blocks.items() if len(dom) > 1)
    for _, h, e in small:
        key = e, h
        if all(contradiction(values, {**blocks, key: (m,)}, groups) for m in blocks[key]):
            return
    for _, h, e in small:
        key = e, h
        if len(blocks[key]) > 1:
            keep = survivors(values, blocks, groups, key)
            if not keep:
                return
            if len(keep) < len(blocks[key]):
                blocks[key] = keep
                if contradiction(values, blocks, groups):
                    return
    raise ValueError("survives the Python replay")
