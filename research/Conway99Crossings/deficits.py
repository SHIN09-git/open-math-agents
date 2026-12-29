"""Local enumeration on seven lines. See deficits.md for the reductions."""

from collections import Counter, defaultdict
from itertools import combinations, product

from excess import charge
from moments import verify_products
from products import product_rule
from resolution import verify_resolutions
from separation import check
from verify import BASE, ensure

LABELS = range(7)


def pair(i, j):
    return (i, j) if i < j else (j, i)


def complements(d):
    """Every labeled set of nongrid pairs, with its given degrees."""
    def choose(i, need, chosen):
        if i == 7:
            yield chosen
            return
        candidates = [j for j in range(i + 1, 7) if need[j]]
        for js in combinations(candidates, need[i]):
            rem = list(need)
            for j in js:
                rem[j] -= 1
            if all(rem[j] <= 5 - i for j in range(i + 1, 7)):
                yield from choose(i + 1, rem, chosen + [(i, j) for j in js])

    yield from choose(0, [6 - x for x in d], [])


def assignments(edges, d, a):
    """Assign the two deficits of each nonedge, with exact row sums."""
    domains = {}
    for i, j in edges:
        choices = []
        for x, y in product(range(3), repeat=2):
            if x + y < 2 or x > a[i] or y > a[j]:
                continue
            if x == 2 and y < 2 and a[i] < 4:
                continue
            if y == 2 and x < 2 and a[j] < 4:
                continue
            choices.append((x, y))
        if not choices:
            return
        domains[i, j] = choices
    order = sorted(edges, key=lambda e: len(domains[e]))
    t = [[0] * 7 for _ in LABELS]
    residual = list(a)
    places = [6 - x for x in d]

    def visit(k, left):
        if k == len(order):
            ensure(not any(residual) and left == 0, "row sums")
            yield t
            return
        i, j = order[k]
        places[i] -= 1
        places[j] -= 1
        for x, y in domains[i, j]:
            loss = x + y - 2
            if loss > left:
                continue
            if not (0 <= residual[i] - x <= 2 * places[i]
                    and 0 <= residual[j] - y <= 2 * places[j]):
                continue
            residual[i] -= x
            residual[j] -= y
            t[i][j], t[j][i] = x, y
            yield from visit(k + 1, left - loss)
            residual[i] += x
            residual[j] += y
        places[i] += 1
        places[j] += 1

    yield from visit(0, sum(a) - 2 * len(edges))


def line_bound(d, a, row):
    """Return a lower bound on E, or None if the fiber cannot occur."""
    reverse = sorted(y for x, y in row if y)
    if reverse in ([1], [2], [1, 2]):
        return None
    loss = sum(x + y - 2 for x, y in row)
    doubles = [y for x, y in row if x == 2]
    mixed = [y for x, y in row if x == 1]
    active = len(row) - len(doubles) - len(mixed)
    bound = max(charge(6 - d, a), loss)
    if a % 2 and len(mixed) < 3:
        bound = max(bound, 3)
    if a % 2 == 0 and mixed and not active:
        bound = max(bound, 2)
    if a == 4 and 0 in doubles:
        if len(doubles) == 2:
            bound = max(bound, 4 * max(doubles))
        else:
            bound = max(bound, 4 if d == 2 or sum(mixed) > 2 else 2)
    return bound + (a - bound) % 2


def vector_test(edges, ng, a, t):
    """Necessary conditions from the patch vectors, their sums and corner edges."""
    oriented = {e for e in edges if sorted((t[e[0]][e[1]], t[e[1]][e[0]])) == [0, 2]}
    ones = {e for e in edges if 1 in (t[e[0]][e[1]], t[e[1]][e[0]])}
    opposite = {e: set() for e in edges}
    orthogonal = []
    groups = []
    for i in LABELS:
        incident = {pair(i, j) for j in ng[i]}
        if incident <= oriented:
            out = {pair(i, j) for j in ng[i] if t[i][j] == 2}
            groups.extend([out, incident - out])
            orthogonal.extend(product(out, incident - out))
        else:
            groups.append(incident)
    for group in groups:
        if len(group) == 2:
            x, y = group
            opposite[x].add(y)
            opposite[y].add(x)

    # Consequences of v_e = -v_f, propagated along the two-element sums.
    root, sign = {}, {}
    classes = defaultdict(list)
    for e in edges:
        if e in root:
            continue
        stack = [(e, 1)]
        while stack:
            f, s = stack.pop()
            if f in root:
                if sign[f] != s:
                    return False
                continue
            root[f], sign[f] = e, s
            classes[e].append(f)
            stack.extend((g, -s) for g in opposite[f])
    for comp in classes.values():
        both = [x for x in comp if x in oriented]
        for s in (1, -1):
            same = [x for x in both if sign[x] == s]
            other = [x for x in both if sign[x] == -s]
            for x, y in combinations(same, 2):
                for z, w in combinations(other, 2):
                    if len(set(x + y)) == 4 and set(x + y) == set(z + w):
                        return False

    orth = {frozenset((root[x], root[y])) for x, y in orthogonal}
    for group in groups:
        if len(group) <= 5 and group <= oriented:
            for three in combinations(group, 3):
                if all(frozenset((root[x], root[y])) in orth
                       for x, y in combinations(three, 2)):
                    return False

    # On a nonedge with a deficit one there is an isolated corner of value two.
    for i, j in ones:
        counts = Counter()
        for e in edges:
            if i not in e and j not in e:
                counts[root[e]] += sign[e]
        if sum(map(abs, counts.values())) <= 1:
            # Cancel opposite pairs only. The remaining actual summand is
            # disjoint from ij, so its value at the isolated corner is <= 1.
            return False

    def separate(x, y):
        # x, y share a label. Does an opposite of one also meet the other?
        for e, f in ((x, y), (y, x)):
            for g in classes[root[e]]:
                if sign[g] != sign[e] and g != f and set(g) & set(f):
                    return True
        return False

    for i in LABELS:
        # If the two inactive symbols are in different pairs, the matching
        # between the far fibers exchanges them.
        if a[i] == 2:
            split = [pair(i, j) for j in ng[i] if t[i][j] == 1]
            if len(split) == 2 and separate(*split):
                return False
        if len(ng[i]) == 3:
            mix = [pair(i, j) for j in ng[i] if t[i][j] == t[j][i] == 1]
            inc = [pair(i, j) for j in ng[i] if t[i][j] == 0]
            if len(mix) == 2 and inc and any(separate(e, inc[0]) for e in mix):
                return False

    return True


def minimum(shape, *, refine=None):
    d, a = zip(*shape)
    smallest = None
    counts = [0] * 4
    for edges in complements(d):
        counts[0] += 1
        ng = [set() for _ in LABELS]
        for i, j in edges:
            ng[i].add(j)
            ng[j].add(i)
        for t in assignments(edges, d, a):
            counts[1] += 1
            costs = [line_bound(d[i], a[i], [(t[i][j], t[j][i]) for j in ng[i]])
                     for i in LABELS]
            if None in costs:
                continue
            counts[2] += 1
            if not vector_test(edges, ng, a, t):
                continue
            counts[3] += 1
            value = sum(costs) if refine is None else refine(shape, ng, t, costs)
            if value is None:  # An optional refinement can rule out this particular table.
                continue
            if smallest is None or value < smallest:
                smallest = value
    return smallest, counts


def verify_shapes(prefix, *, refine=None, deduct_base=True):
    """Return surplus over line charges, or the raw table for a weighted score."""
    """Check each row before using it. A dash denotes an impossible assignment."""
    rules = {}
    totals = [0] * 4
    for line in (BASE / f"{prefix}shapes.txt").read_text(encoding="ascii").splitlines():
        *keys, goal = line.split()
        ensure(len(keys) == 7 and all(len(k) == 2 and k.isdigit() for k in keys),
               "shape format")
        shape = tuple((int(k[0]), int(k[1])) for k in keys)
        ensure(tuple(sorted(shape)) == shape and shape not in rules, "shape order")
        ensure(all(d in (0, 1, 2, 3, 4, 6) and a != 1 and a <= 12 - 2 * d
                   for d, a in shape), "line labels")
        best, counts = minimum(shape, refine=refine)
        expected = None if goal == "-" else int(goal)
        ensure(counts[0] > 0 and best == expected, f"local bound: {line}")
        base = sum(charge(6 - d, a) for d, a in shape)
        rules[shape] = None if best is None else best - (base if deduct_base else 0)
        totals = [u + v for u, v in zip(totals, counts)]
    print(f"{len(rules)} shapes: {totals[0]} labeled graphs, {totals[1]} deficit tables, "
          f"{totals[2]} after line tests, {totals[3]} after vector tests")
    return rules


def with_deficits(rules):
    def local(par, deg, ng, a):
        gain = product_rule(par, deg, ng, a)
        if gain is None:
            return None
        extra = rules.get(tuple(sorted(zip(deg, a))), 0)
        if extra is None:
            return None
        return max(gain, par.tau * extra)

    return local


if __name__ == "__main__":
    verify_resolutions()
    verify_products()
    pattern = "deficits/bound_"
    check(pattern, with_deficits(verify_shapes(pattern)), 1281)
