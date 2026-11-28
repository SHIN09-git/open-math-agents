"""Exact B-coloring search for projections fixed by rotation by six and reflection j -> 1-j.

The reflection and rotation act on the two-color projection only. The third
color is free. This script also checks a partial packing supplied with --packing.
"""
from collections import Counter, defaultdict
from itertools import combinations, product
import argparse
import json
from pathlib import Path

from prism_search import NBR, U, LIMIT, case_colors, local_data, local_rows, energy

COLOR = case_colors("B")
QUOTA, COLOR_PAIRS = local_data(COLOR)
BASE = tuple(i for i, color in enumerate(COLOR) if color != 1)
PAIR_COORDS = tuple(combinations(BASE, 2))
GROUP = tuple(
    tuple(18 * (i // 18) + ((1 - i if reflected else i) + 6 * rotation) % 18
          for i in range(36))
    for reflected, rotation in product(range(2), range(3))
)


def move(row, perm):
    return tuple(sorted(perm[i] for i in row))


def bits(row):
    return sum(1 << i for i in set(row))


def pair_quota(i, j):
    return QUOTA[min(i, j), max(i, j)]


def pack_digits(counts):
    return (bits(i for i, v in enumerate(counts) if v >= 1),
            bits(i for i, v in enumerate(counts) if v >= 2))


def subtract(need, repeat, one, two):
    return need & ~(two | (one & ~repeat)), repeat & ~one


def representative(pair):
    return min(move(pair, perm) for perm in GROUP)


def build_problem():
    coords = sorted({representative(p) for p in PAIR_COORDS})
    cap = [QUOTA[p] for p in coords]
    sources = sorted({representative(p) for p in COLOR_PAIRS[0]})
    # Start with the four short source orbits.
    sources.sort(key=lambda p: len({move(p, g) for g in GROUP}))
    groups, orbits = [], {}
    for k, source in enumerate(sources):
        choices = []
        for j, target in enumerate(COLOR_PAIRS[2]):
            seed = tuple(sorted(source + target))
            orbit = sorted({move(seed, perm) for perm in GROUP})
            counts = Counter(p for row in orbit for p in combinations(row, 2))
            if any(counts[p] > QUOTA[p] for p in coords):
                continue
            code = 60 * k + j
            orbits[code] = orbit
            choices.append((code, *pack_digits([counts[p] for p in coords])))
        groups.append(choices)
    return coords, cap, sources, groups, orbits


def exact_choices(groups, cap):
    suffix = [0] * (len(groups) + 1)
    for k in reversed(range(len(groups))):
        suffix[k] = suffix[k + 1]
        for _, one, _ in groups[k]:
            suffix[k] |= one

    def visit(k, need, repeat, chosen):
        if need & ~suffix[k]:
            return
        if k == len(groups):
            if not (need or repeat):
                yield tuple(chosen)
            return
        for choice, one, two in groups[k]:
            if one & ~need or two & ~repeat:
                continue
            chosen.append(choice)
            yield from visit(k + 1, *subtract(need, repeat, one, two), chosen)
            chosen.pop()

    return visit(0, *pack_digits(cap), [])


def third_problem(rows, vertex):
    cap = [pair_quota(i, vertex) if i in BASE else 0 for i in range(36)]
    pos, _ = pack_digits(cap)
    masks = [bits(r) for r in rows]
    freq = [sum(1 for m in masks if not m & ~pos and (m >> i) & 1) for i in range(36)]
    def choice_key(row):
        return min(freq[i] for i in row), bits(row)
    rows = sorted(rows, key=choice_key)
    return [[(0, 0, 0), (bits(r), bits(r), 0)] for r in rows], cap


def verify_projection(rows):
    assert len(rows) == len(set(rows)) == 60
    assert all(sum(COLOR[i] == c for i in r) == 2 for r in rows for c in (0, 2))
    freq = Counter(p for r in rows for p in combinations(r, 2))
    assert all(freq[p] == QUOTA[p] for p in PAIR_COORDS)
    assert all(move(r, g) in rows for g in GROUP for r in rows)


def enumerate_projections():
    coords, cap, sources, groups, orbits = build_problem()
    selections = list(exact_choices(groups, cap))
    maps = []
    for codes in selections:
        rows = sorted(row for code in codes for row in orbits[code])
        verify_projection(rows)
        choices, targets = third_problem(rows, 2)
        assert next(exact_choices(choices, targets), None) is None
        maps.append(rows)
    assert len(selections) == len({tuple(rows) for rows in maps}) == 12
    assert len(coords) == 52 and sum(map(len, groups)) == 272
    return coords, cap, sources, groups, orbits, selections, maps


def pair_options(s, t):
    common = len(set(s) & set(t))
    cross = sum(U[i][j] for i in s for j in t)
    bound = (LIMIT - energy(s)) * (LIMIT - energy(t))
    possible = []
    for adjacent, center in ((False, 324360), (True, -648720)):
        if common + int(adjacent) > 2 or (center - cross) ** 2 > bound:
            continue
        if adjacent and any((i in a) + len(NBR[i] & set(a)) >= 2
                            for a, b in ((s, t), (t, s)) for i in b):
            continue
        possible.append(adjacent)
    return possible


def forced_conflicts(rows):
    """Return sets of full rows that already violate a necessary graph constraint."""
    edges = [set() for _ in rows]
    conflicts = set()
    full = [k for k, r in enumerate(rows) if len(r) == 6]
    for k, l in combinations(full, 2):
        possible = pair_options(rows[k], rows[l])
        if not possible:
            conflicts.add(frozenset((k, l)))
        elif possible == [True]:
            edges[k].add(l)
            edges[l].add(k)
    for k in full:
        if len(edges[k]) > 8:
            conflicts.add(frozenset([k, *sorted(edges[k])[:9]]))
        for i in range(36):
            budget = 2 - (i in rows[k]) - len(NBR[i] & set(rows[k]))
            matches = sorted(l for l in edges[k] if i in rows[l])
            if len(matches) > budget:
                conflicts.add(frozenset([k, *matches[:budget + 1]]))
    for k, l in combinations(full, 2):
        budget = 2 - len(set(rows[k]) & set(rows[l])) - (l in edges[k])
        common = sorted(edges[k] & edges[l])
        if len(common) > budget:
            conflicts.add(frozenset([k, l, *common[:max(0, budget + 1)]]))
    return conflicts, edges


def verify_packing(path):
    rows = [tuple(r) for r in json.loads(path.read_text(encoding="utf-8"))]
    allowed = {r for r in local_rows(COLOR) if energy(r) <= LIMIT}
    assert len(rows) == len(set(rows)) and set(rows) <= allowed
    counts = Counter(p for r in rows for p in combinations(r, 2))
    assert all(counts[p] <= QUOTA[p] for p in QUOTA)
    assert all(sum(i in row for row in rows) <= 10 for i in range(36))
    statuses = Counter()
    for s, t in combinations(rows, 2):
        choices = pair_options(s, t)
        assert choices
        statuses[tuple(choices)] += 1
    trouble, _ = forced_conflicts(rows)
    assert not trouble
    print("partial packing", len(rows), "pair checks", dict(statuses))
    return rows


def verify_partial_layout(path):
    rows = [tuple(r) for r in json.loads(path.read_text(encoding="utf-8"))]
    projected = [tuple(i for i in r if i in BASE) for r in rows]
    assert len(rows) == len(set(projected)) == 60
    assert all(tuple(sorted(set(r))) == r for r in rows)
    assert all(sum(COLOR[i] == c for i in r) == 2 for r in rows for c in (0, 2))
    assert all(4 <= len(r) <= 6 for r in rows)
    allowed = {}
    for r in local_rows(COLOR):
        if energy(r) <= LIMIT:
            four = tuple(i for i in r if i in BASE)
            allowed.setdefault(four, []).append(set(r))
    assert all(any(set(r) <= option for option in allowed[four]) for r, four in zip(rows, projected))
    counts = Counter(p for r in rows for p in combinations(r, 2))
    assert all(counts[p] <= QUOTA[p] for p in QUOTA)
    assert all(counts[p] == QUOTA[p] for p in PAIR_COORDS)
    assert all(sum(i in row for row in rows) <= 10 for i in range(36))
    for a, b in combinations(rows, 2):
        assert len(set(a) & set(b)) <= 2
        if len(a) == len(b) == 6:
            assert pair_options(a, b)
    trouble, _ = forced_conflicts(rows)
    assert not trouble
    sizes = Counter(map(len, rows))
    projected_set = set(projected)
    symmetric = all(move(r, g) in projected_set for r in projected for g in GROUP)
    print("joint partial layout", dict(sorted(sizes.items())), "near-to-far edges", sum(map(len, rows)),
          "rotation/reflection invariant projection", symmetric)
    return rows


def verify_forced_projection(path):
    rows = [tuple(r) for r in json.loads(path.read_text(encoding="utf-8"))]
    assert len(rows) == len(set(rows)) == 60
    assert all(tuple(sorted(r)) == r for r in rows)
    assert all(len(r) == len(set(r)) == 4 and sum(COLOR[i] == 0 for i in r) == 2
               and sum(COLOR[i] == 2 for i in r) == 2 for r in rows)
    incidence = Counter(p for r in rows for p in combinations(r, 2))
    assert all(incidence[p] == QUOTA[p] for p in PAIR_COORDS)
    forced = {}
    for z in range(36):
        if COLOR[z] != 1:
            continue
        choices, target = third_problem(rows, z)
        options = list(exact_choices(choices, target))
        assert len(options) == 1
        forced[z] = {mask for mask in options[0] if mask}
        assert len(forced[z]) == 10
    overlap = sorted(k for k, r in enumerate(rows) if bits(r) in forced[2] & forced[23])
    assert len(overlap) == 4 and QUOTA[2, 23] == 1
    print("all 12 third-color columns are individually unique", "forced common rows of 2 and 23", overlap)
    return forced


def search_joint(seconds, output):
    """Search necessary conditions for 60 neighborhoods without a prism symmetry assumption."""
    from ortools.sat.python import cp_model

    rows = sorted(row for row in local_rows(COLOR) if energy(row) <= LIMIT)
    model = cp_model.CpModel()
    chosen = [model.new_bool_var(f"r{k}") for k in range(len(rows))]
    model.add(sum(chosen) == 60)
    pairs, triples = defaultdict(list), defaultdict(list)
    for row, variable in zip(rows, chosen):
        for pair in combinations(row, 2):
            pairs[pair].append(variable)
        for triple in combinations(row, 3):
            triples[triple].append(variable)
    for pair, quota in QUOTA.items():
        model.add(sum(pairs[pair]) == quota)
    for variables in triples.values():
        if len(variables) > 1:
            model.add_at_most_one(variables)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_search_workers = 2
    solver.parameters.random_seed = 13007
    print("joint search", len(rows), "six-neighborhoods,", len(QUOTA), "pair equations", flush=True)
    status = solver.solve(model)
    print("joint necessary conditions:", solver.status_name(status), "solver seconds", round(solver.wall_time, 1))
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        candidate = [r for r, x in zip(rows, chosen) if solver.boolean_value(x)]
        counts = Counter(p for r in candidate for p in combinations(r, 2))
        assert len(candidate) == 60 and all(counts[p] == q for p, q in QUOTA.items())
        assert all(len(set(r) & set(t)) <= 2 for r, t in combinations(candidate, 2))
        conflicts, _ = forced_conflicts(candidate)
        print("violations of the additional forced-edge checks:", len(conflicts))
        if output:
            output.write_text(json.dumps(candidate), encoding="utf-8")


def verify_signed_row():
    seed = (0, 8, 9, 11, 21, 31)
    weights = {(0, 8): 1, (6, 8): 1, (7, 8): 2, (8, 12): -2, (8, 13): -2,
               (8, 14): 1, (8, 21): 1, (8, 24): 1, (8, 28): -1, (8, 29): -1,
               (8, 30): -2, (8, 32): 1, (13, 31): 2}
    signed_quota = sum(w * QUOTA[p] for p, w in weights.items())
    def score(row):
        return sum(w for (i, j), w in weights.items() if i in row and j in row)
    assert signed_quota == -2 and score(seed) == 2
    # A second far neighbor at point 8 cannot be adjacent to the seed far vertex:
    # near vertex 9 is already a common neighbor of point 8 and the seed vertex.
    assert 8 in seed and 9 in seed and 9 in NBR[8]
    slack = LIMIT - energy(seed)
    assert slack == 3716
    negative = 0
    for a, b, c in product(*COLOR_PAIRS):
        row = a + b + c
        if score(row) >= 0 or any(pair_quota(i, j) == 0 for i, j in combinations(row, 2)):
            continue
        negative += 1
        assert 8 in row
        cross = sum(U[i][j] for i in seed for j in row)
        assert (324360 - cross) ** 2 > slack * (LIMIT - energy(row))
    images = set()
    for swap, reflect, turn in product(range(2), range(2), range(6)):
        perm = tuple(18 * ((i // 18 + swap) % 2) +
                     ((1 - i if reflect else i) + 3 * turn) % 18 for i in range(36))
        assert all({perm[j] for j in NBR[i]} == NBR[perm[i]] for i in range(36))
        assert all((COLOR[i] == COLOR[j]) == (COLOR[perm[i]] == COLOR[perm[j]])
                   for i, j in combinations(range(36), 2))
        images.add(move(seed, perm))
    all_rows = {r for r in local_rows(COLOR) if energy(r) <= LIMIT}
    assert len(images) == 24 and images <= all_rows
    print("signed certificate: seed score 2, remaining demand -4,", negative,
          "negative-score rows ruled out,", len(images), "labeled seed images")
    return images


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packing", type=Path)
    parser.add_argument("--partial", type=Path, action="append", default=[])
    parser.add_argument("--forced-projection", type=Path)
    parser.add_argument("--joint-seconds", type=float, help="also try the unrestricted 60-row model")
    parser.add_argument("--joint-output", type=Path, help="save a solution of that model if found")
    args = parser.parse_args()
    coords, cap, sources, groups, orbits, sols, maps = enumerate_projections()
    print("source-pair orbits", len(sources), "admissible orbits of four-point sets", len(orbits))
    print("complete two-color projections", len(sols), "extendible at near vertex 2", 0)
    excluded = verify_signed_row()
    packing = None
    if args.packing:
        packing = verify_packing(args.packing)
        assert not (set(packing) & excluded)
        projection = {tuple(i for i in r if i in BASE) for r in packing}
        print("packing contained in one of the twelve invariant layouts:",
              any(projection <= set(layout) for layout in maps))
    for layout_path in args.partial:
        layout = verify_partial_layout(layout_path)
        assert not (set(layout) & excluded)
    if args.forced_projection:
        verify_forced_projection(args.forced_projection)
        if packing is not None:
            other = set(map(tuple, json.loads(args.forced_projection.read_text(encoding="utf-8"))))
            print("packing contained in the forced-overlap layout:", projection <= other)
    if args.joint_seconds is not None:
        if args.joint_seconds <= 0:
            parser.error("--joint-seconds must be positive")
        search_joint(args.joint_seconds, args.joint_output)

