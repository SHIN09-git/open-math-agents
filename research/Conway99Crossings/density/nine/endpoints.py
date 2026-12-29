"""Check the four tables using two endpoint differences. Python 3.10+, standard library.

Run next to four58.txt. No imports from either the search or the block verifier.
An option for one block is a tuple of four row masks, with column zero at bit 0.
"""
import argparse
from collections import Counter, deque
from functools import cache, lru_cache
from itertools import combinations, product
from pathlib import Path

PAIRS = tuple(combinations(range(7), 2))
GROUPS = range(len(PAIRS))
CELLS = range(4)
EDGES = ("02", "04", "13", "15", "25", "26", "34", "36", "45", "46", "56")
COLS = tuple(PAIRS.index(tuple(map(int, e))) for e in EDGES)
MASKS = [tuple(m for m in range(16) if m.bit_count() == k) for k in range(5)]
SHARED = PAIRS.index((4, 5))
SIGNS = tuple(tuple(1 if j in pair else -1 for j in CELLS)
              for pair in combinations(CELLS, 2))
ZERO = (0, 0, 0, 0)


def inputs():
    tables = []
    for line in Path(__file__).with_name("four58.txt").read_text("ascii").splitlines():
        kind, tag, weight, text = line.split()
        if ((kind, tag, weight) != ("B", "".join(EDGES), "1") or len(text) != 924
                or not set(text) <= set("0123456")):
            raise ValueError("unexpected input")
        rows = [tuple(int(c)-4 for c in text[i:i+11]) for i in range(0, len(text), 11)]
        tables.append(tuple(tuple(rows[i:i+4]) for i in range(0, 84, 4)))
    if len(tables) != 4 or len(set(tables)) != 4:
        raise ValueError("need four distinct tables")
    return tables


@cache
def transpose(a):
    return tuple(sum(((row >> j) & 1) << i for i, row in enumerate(a)) for j in CELLS)


@cache
def matrices(left, right, diagonal):
    result = []
    for a in product(*(MASKS[m] for m in left)):
        b = transpose(a)
        if diagonal and (a != b or any(a[i] & (1 << i) for i in CELLS)):
            continue
        if tuple(row.bit_count() for row in b) == right:
            result.append(a)
    return tuple(result)


def initial(table):
    margins = {}
    for e, h in product(GROUPS, repeat=2):
        base = 2 if e == h else 1-len(set(PAIRS[e]) & set(PAIRS[h]))
        margins[e, h] = tuple(base-(r[COLS.index(h)] if h in COLS else 0) for r in table[e])
        if not all(0 <= m <= 4 for m in margins[e, h]):
            raise ValueError("bad margin")
    if any(sum(margins[e, h][x] for h in GROUPS) != 12 for e in GROUPS for x in CELLS):
        raise ValueError("wrong number of corner neighbours")
    return {(e, h): matrices(margins[e, h], margins[h, e], e == h)
            for e, h in margins}


def pack(row):
    # Each coordinate of a residual has magnitude < 128. No modular reduction.
    return sum(v << (7*j) for j, v in enumerate(row))


def signings(table, values, label, all_rows):
    """Balance on the six groups. Swap endpoints and permute identical rows."""
    groups = [e for e in GROUPS if label in PAIRS[e]]
    delta = {e: [sum(x*y for x, y in zip(values[e], s)) for s in SIGNS] for e in groups}
    seen = set()
    result = []
    count = 0
    # Fix a plus at the first corner in the first group to choose the endpoint order.
    for indices in product(range(3), *[range(6)]*5):
        if sum(delta[e][j] for e, j in zip(groups, indices)):
            continue
        count += 1
        signs = {e: SIGNS[i] for e, i in zip(groups, indices)}
        if all_rows:
            result.append(signs)
            continue

        def key(direction):
            return tuple(tuple(sorted((r, direction*y) for r, y in zip(table[e], s)))
                         for e, s in signs.items())

        canonical = min(key(1), key(-1))
        if canonical not in seen:
            seen.add(canonical)
            result.append(signs)
    return count, result


def partial(terms):
    # For each attainable sum, mark every choice on a path to it.
    sums = {0: 0}
    for term in sorted(terms, key=len):
        new = {}
        for a, used in sums.items():
            for v, marks in term.items():
                new[a+v] = new.get(a+v, 0) | used | marks
        sums = new
    return sums


def supported(target, terms):
    sides, sizes = [[], []], [1, 1]
    for term in sorted(terms, key=len, reverse=True):
        s = int(sizes[0] > sizes[1])
        sides[s].append(term)
        sizes[s] *= len(term)
    left, right = map(partial, sides)
    keep = 0
    for v, marks in left.items():
        if target-v in right:
            keep |= marks | right[target-v]
    return keep


@lru_cache(maxsize=16384)
def masks(options, x):
    return tuple({a[x] for a in options})


def reduce_rows(before, values, *signs):
    """For each x enforce (B R)_x = -4 R_x and (B y)_x = 0 together."""
    domains = before.copy()
    sums = []
    for h in GROUPS:
        w = list(values[h])
        for j, y in enumerate(signs, 11):
            w = [a+(b << (7*j)) for a, b in zip(w, y.get(h, ZERO))]
        sums.append([sum(w[i] for i in CELLS if m >> i & 1) for m in range(16)])
    order = sorted(GROUPS, key=lambda e: -sum(e in y for y in signs))
    queue = deque(order)
    pending = set(order)
    while queue:
        e = queue.popleft()
        pending.remove(e)
        for x in CELLS:
            target = -4*values[e][x]
            terms, variable = [], []
            for h in GROUPS:
                term = {}
                for m in masks(domains[e, h], x):
                    v = sums[h][m]
                    term[v] = term.get(v, 0) | (1 << (16*h+m))
                if not term:
                    return None
                if len(term) == 1:
                    target -= next(iter(term))
                else:
                    terms.append(term)
                    variable.append(h)
            if not terms:
                if target:
                    return None
                continue
            keep = supported(target, terms)
            if not keep:
                return None
            for h in variable:
                prev = domains[e, h]
                subset = tuple(a for a in prev if keep >> (16*h+a[x]) & 1)
                if len(subset) == len(prev):
                    continue
                domains[e, h] = subset
                domains[h, e] = tuple(map(transpose, subset))
                for f in (e, h):
                    if f not in pending:
                        queue.append(f)
                        pending.add(f)
    return domains


def partition(y):
    """The pair containing corner 0, identified by its other member."""
    s = y[SHARED]
    return next(i for i in (1, 2, 3) if s[i] == s[0])


def check(k, table, all_rows):
    if len(set(table[SHARED])) != 4 and not all_rows:
        raise ValueError("use --all-rows for repeated rows in group 45")
    values = [tuple(map(pack, block)) for block in table]
    base = reduce_rows(initial(table), values)
    if base is None:
        raise ValueError("unexpected failure before adding signs")

    def survivors(label):
        count, options = signings(table, values, label, all_rows)
        live = [s for s in options if reduce_rows(base, values, s) is not None]
        counts = Counter(map(partition, live))
        print("table", k, "line", label, "balanced", count, "tested", len(options),
              "live", len(live), "by partner of 0", *(counts[i] for i in (1, 2, 3)),
              flush=True)
        return live

    left, right = survivors(4), survivors(5)
    tried = 0
    for y, z in product(left, right):
        if partition(y) == partition(z):
            continue
        tried += 1
        if reduce_rows(base, values, y, z) is not None:
            raise ValueError(f"table {k} has a surviving pair")
    print("table", k, "pairs tried", tried, "left 0", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-rows", action="store_true",
                        help="do not identify signings under permutations of identical rows")
    args = parser.parse_args()
    for number, table in enumerate(inputs(), 1):
        check(number, table, args.all_rows)
