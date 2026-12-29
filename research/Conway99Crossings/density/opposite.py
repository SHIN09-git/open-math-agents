"""At most ten repetitions for point degrees 2222446. See opposite.md."""
from collections import Counter
from functools import cache, lru_cache
from itertools import combinations, combinations_with_replacement
import sys

from check import margins, propagate, record
from layers import GROUPS, PAIRS, moment_tables, null_rows, totals


def edge(name):
    return PAIRS.index(tuple(map(int, name)))


F = tuple(map(edge, "13 14 25 26 34 35 36 45 46 56".split()))
DIAGONALS = tuple(map(edge, "13 14 25 26 34 56".split()))
COLUMNS = tuple(map(edge, "13 25 34 35".split()))
OPPOSITE = {
    edge("01"): ((edge("25"), 2), (edge("26"), 2), (edge("56"), 2)),
    edge("02"): ((edge("13"), 2), (edge("14"), 2), (edge("34"), 1)),
}


def permit(e, block):
    if e in DIAGONALS:
        return all(row[e] == 1 for row in block)
    return all(sum(row[f] < 0 for row in block) >= required
               for f, required in OPPOSITE.get(e, ()))


# The 55 simultaneous interval tests use digits of 12 bits each. For any
# partial choice plus bounds on the rest, one coordinate has magnitude at
# most 84*16. Its target has magnitude at most 7*4*4. The total difference
# is below 2048, so adding 2048 per digit prevents all carries and borrows.
COORDS = tuple(combinations_with_replacement(F, 2))
MID = sum(2048 << (12*i) for i in range(len(COORDS)))


def pack(values):
    return sum(v << (12*i) for i, v in enumerate(values))


@cache
def moments(block):
    return tuple(sum(row[i]*row[j] for row in block) for i, j in COORDS)


def combine(indices, _basis_target):
    """Reconstruct the whole Gram target from the prescribed first moments."""
    first = {e: totals(next(iter(indices[e].values()))[0]) for e in F}
    target = pack(7*first[i][j] for i, j in COORDS)
    order = sorted(GROUPS, key=lambda e: len(indices[e]))
    tables = []
    low, high = [0]*22, [0]*22
    for j, e in enumerate(order):
        # Each list has a common second moment on the basis, hence on F.
        entries = [(moments(blocks[0]), blocks) for blocks in indices[e].values()]
        tables.append([(pack(moment), blocks) for moment, blocks in entries])
        cols = list(zip(*(moment for moment, _ in entries)))
        low[j], high[j] = pack(map(min, cols)), pack(map(max, cols))
    for j in range(20, -1, -1):
        low[j] += low[j+1]
        high[j] += high[j+1]

    @lru_cache(maxsize=100000)
    def steps(j, need):
        if j == 21:
            return need == 0
        choices = []
        lower = MID + need - low[j+1]
        upper = MID + high[j+1] - need
        for val, blocks in tables[j]:
            if ((lower-val) & (upper+val) & MID) != MID:
                continue
            if steps(j+1, need-val):
                choices.append((need-val, blocks))
        return choices

    table = [None]*21

    def visit(j, need):
        if j == 21:
            yield tuple(table)
            return
        for rem, blocks in steps(j, need):
            for block in blocks:
                table[order[j]] = block
                yield from visit(j+1, rem)

    yield from visit(0, target)
    steps.cache_clear()


@cache
def codes(block):
    # Additive encoding of four columns for the single-vertex test. Each
    # difference from the target has magnitude <= 12*4 + 4*4 < 256.
    return tuple(sum(row[f] << (8*i) for i, f in enumerate(COLUMNS)) for row in block)


@lru_cache(maxsize=35000)
def sums(terms):
    if not terms:
        return frozenset((0,))
    partial = sums(terms[:-1])
    return frozenset(v+t for t in terms[-1] for v in partial)


@lru_cache(maxsize=120000)
def attainable(target, terms):
    middle = len(terms) // 2
    left, right = sums(terms[:middle]), sums(terms[middle:])
    if len(left) > len(right):
        left, right = right, left
    return any(target-x in right for x in left)


@cache
def possible(e, h, block, n):
    pool = [v for v, d in zip(codes(block), margins(h, e, block)) if d]
    return tuple(sorted(set(map(sum, combinations(pool, n)))))


@cache
def requirements(e, block):
    out = []
    degree = margins(e, e, block)
    for x, v in enumerate(codes(block)):
        pool = [a for i, a in enumerate(codes(block)) if x != i and degree[i]]
        own = tuple(sorted(set(map(sum, combinations(pool, degree[x])))))
        other = [(h, margins(e, h, block)[x]) for h in GROUPS
                 if h != e and margins(e, h, block)[x]]
        out.append((-4*v, own, other))
    return out


def individual(table):
    """Allow each corner its own choice of neighbours, testing projected Av=-4v."""
    for e in GROUP_ORDER:
        for target, own, other in requirements(e, table[e]):
            terms = [own]
            for h, n in other:
                choices = possible(e, h, table[h], n)
                if len(choices) == 1:
                    target -= choices[0]
                else:
                    terms.append(choices)
            if not attainable(target, tuple(terms)):
                return False
    return True


# Test the two opposite groups first. The order only affects runtime.
GROUP_ORDER = tuple(dict.fromkeys((*OPPOSITE, *DIAGONALS, *F, *GROUPS)))


def check(dump):
    basis, rows = null_rows(F)
    count = Counter()
    for table in moment_tables(F, basis, rows, count, permit=permit, combine=combine):
        if not individual(table):
            continue
        count["vertex"] += 1
        if dump:
            print("V", record(F, table))
        if propagate(table, basis) is not None:
            raise ValueError("table survives block propagation", record(F, table))
    print("Filtering totals:", dict(count))
    if count != {"first": 187, "gram": 81, "tables": 2374040, "vertex": 2859}:
        raise ValueError("check the repetition census")
    print("Point degrees 2222446 imply at most ten repetitions.")


if __name__ == "__main__":
    if sys.argv[1:] not in ([], ["--tables"]):
        raise SystemExit("usage: python3 -B opposite.py [--tables]")
    check(bool(sys.argv[1:]))
