"""Classify and replay the symmetry subcases for the projection on colors 0 and 2."""
import argparse
from collections import Counter
from functools import cache
from itertools import combinations, product
from pathlib import Path

from b_asymmetric_projection import (HERE, column_choices, extensions_by_quad, mask, projections_by_orbits,
                                     quota, quota_extensions)
from b_fresh_search import shifted_row
from b_fresh_verify import verify as verify_exclusions
from b_neighborhoods import COLOR, NBR, QUOTA


# (a,b,c) denotes R^a F^b S^c. R shifts by three, F sends j to 1-j, S swaps the rings.
GROUP = tuple(product(range(6), range(2), range(2)))
IDENTITY = (0, 0, 0)
ROTATION = (1, 0, 0)
GLIDE = (1, 0, 1)
KEPT = tuple(i for i, c in enumerate(COLOR) if c != 1)
OMITTED = tuple(i for i, c in enumerate(COLOR) if c == 1)


def compose(g, h):
    return ((g[0] + (-1 if g[1] else 1) * h[0]) % 6, g[1] ^ h[1], g[2] ^ h[2])


def move(row, g):
    a, b, c = g
    return tuple(sorted(18 * ((i // 18) ^ c) + ((1 - i if b else i) + 3 * a) % 18 for i in row))


def generated(generators):
    elements = {IDENTITY}
    pending = [IDENTITY]
    for h in pending:
        for g in generators:
            item = compose(g, h)
            if item not in elements:
                elements.add(item)
                pending.append(item)
    return frozenset(elements)


def minimal_subgroups():
    identity = frozenset([IDENTITY])
    pending = [identity]
    subgroups = {identity}
    for group in pending:
        for g in GROUP:
            if g not in group:
                larger = generated((*group, g))
                if larger not in subgroups:
                    subgroups.add(larger)
                    pending.append(larger)
    allowed = [h for h in subgroups if len(h) >= 4 and ROTATION not in h and GLIDE not in h]
    minimal = [h for h in allowed if not any(k < h for k in allowed)]
    inverse = {g: next(a for a in GROUP if compose(a, g) == IDENTITY) for g in GROUP}
    represented = set()
    representatives = []
    for h in sorted(minimal, key=lambda s: (len(s), sorted(s))):
        if h not in represented:
            representatives.append(h)
            represented.update(frozenset(compose(compose(g, x), inverse[g]) for x in h) for g in GROUP)
    assert set(minimal) == represented and all(any(k <= h for k in represented) for h in allowed)
    for g in GROUP:
        assert {move((i,), g)[0] for i in KEPT} == set(KEPT)
        assert all(QUOTA[move(p, g)] == n for p, n in QUOTA.items())
        for i in range(36):
            target = move((i,), g)[0]
            assert (COLOR[i] == 1) == (COLOR[target] == 1)
            assert set(move(tuple(NBR[i]), g)) == NBR[target]
            assert all((COLOR[i] == COLOR[j]) == (COLOR[target] == COLOR[move((j,), g)[0]])
                       for j in range(36))
    assert len({tuple(move((i,), g)[0] for i in range(36)) for g in GROUP}) == len(GROUP)
    return representatives


def generator_names(group):
    for n in (0, 1, 2, 3):
        for generators in combinations(sorted(group - {IDENTITY}), n):
            if generated(generators) == group:
                return tuple("".join(f for f in ((f"R^{a}" if a else ""), ("F" if b else ""),
                                                  ("S" if c else "")) if f) for a, b, c in generators)
    raise ValueError(group)


def get_extensions(strict):
    if strict:
        return extensions_by_quad(1, verify_exclusions(HERE / "b-fresh-exclusions.json"))
    return quota_extensions(1)


def individual_columns(quads, extensions, stop_at_empty=False):
    points = [mask(q) for q in quads]
    through = {i: mask(k for k, row in enumerate(quads) if i in row) for i in KEPT}
    choices = [extensions[q] for q in quads]
    options = {}
    for z in OMITTED:
        options[z] = column_choices(through, points, z, choices, KEPT)
        if stop_at_empty and not options[z]:
            break
    return options


def incompatible_pair(columns):
    return next(((z, y) for z, y in combinations(OMITTED, 2) if not any(
        (a & b).bit_count() == quota(z, y) for a in columns[z] for b in columns[y])), None)


def enumerate_case(group, extensions, seconds=None, obstructions=None):
    @cache
    def orbit(row):
        return sorted({move(row, g) for g in group})
    from time import monotonic
    start = monotonic()
    count = Counter()
    for quads in projections_by_orbits(extensions, KEPT, orbit):
        if seconds is not None and monotonic() - start > seconds:
            count["partial"] = 1
            break
        projected = set(quads)
        if any({shifted_row(r, swap) for r in quads} == projected for swap in (False, True)):
            count["symmetric"] += 1
            continue
        assert len(projected) == 60
        count["asymmetric"] += 1
        columns = individual_columns(quads, extensions, stop_at_empty=True)
        if len(columns) == 12 and all(columns.values()):
            count["all_individual"] += 1
            if incompatible_pair(columns) is not None:
                count["pair_obstruction"] += 1
                if obstructions is not None:
                    obstructions.add(tuple(quads))
            else:
                from b_asymmetric_projection import combine_columns
                for _ in combine_columns(quads, [extensions[q] for q in quads], columns):
                    count["joint"] += 1
    return count


def write_native(path, group, extensions):
    """Export orbit incidences and per-vertex domains for the C++ projection enumerator."""
    @cache
    def orbit(row):
        return sorted({move(row, g) for g in group})
    keys = sorted({orbit(p)[0] for p in combinations(KEPT, 2) if QUOTA[p]})
    pair_index = {p: j for j, p in enumerate(keys)}
    rows = sorted(extensions)
    index = {q: k for k, q in enumerate(rows)}
    blocks = []
    for q in rows:
        block = orbit(q)
        if q != block[0]:
            continue
        assert all(v in index for v in block)
        counts = Counter(p for v in block for p in combinations(v, 2))
        if any(n > QUOTA[p] for p, n in counts.items()):
            continue
        blocks.append(([index[v] for v in block], [(pair_index[p], n) for p, n in counts.items() if p in pair_index]))
    with path.open("w", encoding="ascii") as f:
        print(len(keys), len(rows), len(blocks), file=f)
        print(*(QUOTA[p] for p in keys), file=f)
        for q in rows:
            print(mask(q), mask({i for pair in extensions[q] for i in pair}), file=f)
        for members, incidences in blocks:
            print(len(members), *members, len(incidences), *(x for pair in incidences for x in pair), file=f)
        for z in OMITTED:
            print(z, mask(i for i in KEPT if quota(i, z) > 0), mask(i for i in KEPT if quota(i, z) > 1), file=f)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", help="1..12, identity, rotation6, swap_rotate9, or reflection")
    parser.add_argument("--strict", action="store_true", help="use the individually screened six-point candidates")
    parser.add_argument("--export", type=Path, help="write the input for the C++ enumerator")
    parser.add_argument("--write-obstructions", type=Path, help="rebuild the 68-case Lean data using only pair quotas")
    args = parser.parse_args()
    groups = minimal_subgroups()
    cases = {str(k): g for k, g in enumerate(groups, 1)}
    cases.update(identity=generated([]), rotation6=generated([(2, 0, 0)]),
                 swap_rotate9=generated([(3, 0, 1)]), reflection=generated([(0, 1, 0)]))
    if args.case and args.case not in cases:
        parser.error(f"unknown case {args.case}")
    if args.export and not args.case:
        parser.error("--export requires --case")
    if args.write_obstructions and (args.case or args.strict or args.export):
        parser.error("--write-obstructions uses all 12 cases in the quota-only search")
    domain = get_extensions(args.strict)
    if args.export:
        write_native(args.export, cases[args.case], domain)
    else:
        proofs = set() if args.write_obstructions else None
        for key in ([args.case] if args.case else [str(k + 1) for k in range(len(groups))]):
            group = cases[key]
            print("case", key, "generators", generator_names(group),
                  dict(enumerate_case(group, domain, obstructions=proofs)), flush=True)
        if proofs is not None:
            from b_column_obstructions import write_obstructions
            print("distinct incompatible projections:", write_obstructions(args.write_obstructions, proofs))
