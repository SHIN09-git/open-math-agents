"""Test two-color projections and complete the omitted color without imposing symmetry on it."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from pathlib import Path
import argparse
import hashlib
import json

from b_fresh_verify import images, read_packing, verify as verify_exclusions
from b_fresh_search import shifted_row
from b_fixed_extension import clique_counts, residual_graph
from b_neighborhoods import COLOR, COLOR_PAIRS, QUOTA, forced_conflicts, verify_packing
from prism_search import LIMIT, energy, local_rows


HERE = Path(__file__).resolve().parent


def positions(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length() - 1
        bits ^= bit


def mask(vertices):
    return sum(1 << i for i in vertices)


def quota(i, j):
    return QUOTA[tuple(sorted((i, j)))]


def extensions_by_quad(missing, excluded):
    extensions = defaultdict(set)
    for row in local_rows(COLOR):
        if energy(row) <= LIMIT and row not in excluded:
            quad = tuple(i for i in row if COLOR[i] != missing)
            extensions[quad].add(tuple(i for i in row if COLOR[i] == missing))
    return extensions


def quota_extensions(missing):
    """Every pair appearing in a neighborhood must have positive common-neighbor quota."""
    extensions = defaultdict(set)
    for parts in product(*COLOR_PAIRS):
        row = tuple(sorted(parts[0] + parts[1] + parts[2]))
        if all(QUOTA[p] > 0 for p in combinations(row, 2)):
            extensions[tuple(i for i in row if COLOR[i] != missing)].add(parts[missing])
    return extensions


def column_choices(through, quad_masks, vertex, choices, kept, first_only=False):
    once = mask(i for i in kept if quota(i, vertex) > 0)
    twice = mask(i for i in kept if quota(i, vertex) == 2)
    pool = mask(k for k, points in enumerate(quad_masks)
                if not (points & ~once) and any(vertex in pair for pair in choices[k]))

    def visit(need, repeat, remaining, selected):
        if not need:
            yield selected
            return
        best = len(quad_masks) + 1
        domain = 0
        for i in positions(need):
            options = through[i] & remaining
            count = options.bit_count()
            if count < 1 + ((repeat >> i) & 1):
                return
            if count < best:
                domain, best = options, count
        for k in positions(domain):
            remaining &= ~(1 << k)
            points = quad_masks[k]
            finished = points & ~repeat
            available = remaining
            for i in positions(finished):
                available &= ~through[i]
            yield from visit(need & ~finished, repeat & ~points, available, selected | (1 << k))

    answers = visit(once, twice, pool, 0)
    return next(answers, None) if first_only else list(answers)


def combine_columns(quads, choices, columns):
    order = sorted(columns, key=lambda z: len(columns[z]))
    selected = {}

    def visit(depth, once, twice):
        if depth == len(order):
            assert twice == (1 << 60) - 1
            joined = []
            for k, quad in enumerate(quads):
                pair = tuple(sorted(z for z, cells in selected.items() if (cells >> k) & 1))
                if pair not in choices[k]:
                    return
                joined.append(tuple(sorted(quad + pair)))
            yield joined
            return
        z = order[depth]
        for cells in columns[z]:
            if cells & twice:
                continue
            if any((cells & previous).bit_count() != quota(z, y) for y, previous in selected.items()):
                continue
            selected[z] = cells
            yield from visit(depth + 1, once | cells, twice | (once & cells))
            del selected[z]

    yield from visit(0, 0, 0)


def finish_projection(quads, missing, extensions, cuts, output, eligible=None, on_solution=None):
    kept = [i for i, c in enumerate(COLOR) if c != missing]
    omitted = [i for i, c in enumerate(COLOR) if c == missing]
    target = Counter(p for s in quads for p in combinations(s, 2))
    assert len(quads) == len(set(quads)) == 60
    assert all(target[i, j] == QUOTA[i, j] for i, j in combinations(kept, 2))
    quad_masks = [mask(s) for s in quads]
    through = {i: mask(k for k, row in enumerate(quads) if i in row) for i in kept}
    choices = [extensions[q] for q in quads]
    columns = {}
    for z in omitted:
        columns[z] = column_choices(through, quad_masks, z, choices, kept)
        if not columns[z]:
            return 0, 0, 0
        assert all(s.bit_count() == 10 for s in columns[z])
    combinations_found = valid = 0
    for rows in combine_columns(quads, choices, columns):
        combinations_found += 1
        if eligible is not None:
            legal = eligible()
            if any(tuple(i for i in row if COLOR[i] == missing) not in legal.get(quad, ())
                   for row, quad in zip(rows, quads)):
                continue
        pack = set(rows)
        if cuts is None:
            cuts = overlap_cuts()
        if any(len(pack & old) > cap for old, cap in cuts):
            continue
        if any({shifted_row(r, g) for r in rows} == pack for g in (False, True)):
            continue
        if forced_conflicts(rows)[0]:
            continue
        counts = Counter(p for row in rows for p in combinations(row, 2))
        assert all(counts[p] == q for p, q in QUOTA.items())
        valid += 1
        output.mkdir(exist_ok=True, parents=True)
        content = json.dumps(sorted(rows))
        digest = hashlib.sha256(content.encode()).hexdigest()[:20]
        path = output / (digest + ".json")
        path.write_text(content, encoding="utf-8")
        if on_solution is not None:
            on_solution(path)
    return 1, combinations_found, valid


@cache
def overlap_cuts():
    result = []
    for name, cap in (("b-six-packing.json", 28), ("b-fresh-packing-51.json", 30),
                      ("b-fresh-packing-51-alternate.json", 31)):
        packing = read_packing(HERE / name)
        for group in {frozenset(a) for a in zip(*(images(r) for r in packing))}:
            result.append((group, cap))
    return result


def check_witness(path, excluded, cuts):
    rows = verify_packing(path)
    pack = set(rows)
    assert not pack & excluded and all(len(pack & old) <= cap for old, cap in cuts)
    names = ("b-six-packing.json", "b-fresh-packing-51.json", "b-fresh-packing-51-alternate.json")
    print(path.name, "overlaps with the three reference lists:",
          [len(pack & read_packing(HERE / n)) for n in names])
    for swap in (False, True):
        witnesses = sorted(r for r in rows if shifted_row(r, swap) not in pack)
        assert witnesses
        print("swap rings:", swap, "rows mapped outside:", len(witnesses),
              "example:", witnesses[0], "maps to", shifted_row(witnesses[0], swap))
    print("residual clique counts:", clique_counts(residual_graph(rows)[1]))


def projected_cases(name, extensions, missing=1):
    if name not in ("rotation", "glide"):
        raise ValueError(name)
    swap = name == "glide"
    assert swap or missing == 1

    def orbit(row):
        points = set()
        for _ in range(6):
            points.add(row)
            row = shifted_row(row, swap)
        return sorted(points)

    kept = [i for i, c in enumerate(COLOR) if c != missing]
    yield from projections_by_orbits(extensions, kept, orbit)


def projections_by_orbits(extensions, kept, orbit):
    """Enumerate complete two-color lists invariant under the supplied group action."""
    keys = sorted({min(orbit(p)) for p in combinations(kept, 2) if QUOTA[p]})
    lookup = {p: i for i, p in enumerate(keys)}
    cap1 = mask(i for i, p in enumerate(keys) if QUOTA[p] == 1)
    all_pairs = (1 << len(keys)) - 1
    blocks, uses, doubles = [], [], []
    for row in sorted(extensions):
        block = orbit(row)
        if row != block[0]:
            continue
        assert all(s in extensions for s in block)
        counts = Counter(p for s in block for p in combinations(s, 2))
        if any(n > QUOTA[p] for p, n in counts.items()):
            continue
        blocks.append(block)
        uses.append(mask(lookup[p] for p in counts if p in lookup))
        doubles.append(mask(lookup[p] for p, n in counts.items() if p in lookup and n == 2))
    by_pair = [mask(k for k, b in enumerate(uses) if (b >> j) & 1) for j in range(len(keys))]
    by_double = [mask(k for k, b in enumerate(doubles) if (b >> j) & 1) for j in range(len(keys))]
    universe = (1 << len(blocks)) - 1
    permitted = []
    for k, b in enumerate(uses):
        blocked = 1 << k
        for j in positions(b):
            blocked |= by_pair[j] if ((cap1 | doubles[k]) >> j) & 1 else by_double[j]
        permitted.append(universe & ~blocked)

    def visit(available, touched, filled, selected):
        if filled == all_pairs:
            yield sorted(q for k in selected for q in blocks[k])
            return
        best = len(blocks) + 1
        domain = 0
        for j in positions(all_pairs ^ filled):
            options = available & by_pair[j]
            n = options.bit_count()
            if not n or (n == 1 and not ((cap1 | touched) >> j & 1) and not options & by_double[j]):
                return
            if n < best:
                best, domain = n, options
        for k in positions(domain):
            available ^= 1 << k
            next_pool = available & permitted[k]
            newly = touched & uses[k]
            for j in positions(newly):
                next_pool &= ~by_pair[j]
            yield from visit(next_pool, touched | uses[k], filled | newly | doubles[k] | (uses[k] & cap1),
                             selected + [k])

    yield from visit(universe, 0, 0, [])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("case", choices=("rotation", "glide", "file", "packing"))
    parser.add_argument("--missing", type=int, choices=(0, 1, 2), default=1)
    parser.add_argument("--quads", type=Path, help="numbered four-point sets for file mode")
    parser.add_argument("--patterns", type=Path, help="space-separated four-point set IDs on each line")
    parser.add_argument("--packing", type=Path, help="a partial neighborhood list to verify")
    parser.add_argument("--counts-only", action="store_true", help="enumerate projections using just pair quotas")
    parser.add_argument("--output", type=Path, help="directory for complete admissible lists")
    args = parser.parse_args()
    if args.case == "packing" and not args.packing:
        parser.error("packing requires --packing")
    if args.case != "packing" and not args.output:
        parser.error("the search requires --output")
    if args.case == "file" and not (args.quads and args.patterns):
        parser.error("file requires both --quads and --patterns")
    if args.case == "rotation" and args.missing != 1:
        parser.error("rotation preserves the projected colors when --missing is 1")
    if args.case == "packing":
        excluded = verify_exclusions(HERE / "b-fresh-exclusions.json")
        check_witness(args.packing, excluded, overlap_cuts())
        raise SystemExit(0)

    @cache
    def eligible():
        return extensions_by_quad(args.missing, verify_exclusions(HERE / "b-fresh-exclusions.json"))

    extensions = quota_extensions(args.missing) if args.counts_only else eligible()
    if args.case == "file":
        table = [tuple(r) for r in json.loads(args.quads.read_text(encoding="utf-8"))]
        patterns = ([table[int(k)] for k in line.split()]
                    for line in args.patterns.read_text(encoding="utf-8").splitlines() if line.strip())
    else:
        patterns = projected_cases(args.case, extensions, args.missing)
    count = survived = joined = passed = 0
    for quads in patterns:
        a, b, c = finish_projection(quads, args.missing, extensions, None, args.output,
                                     eligible if args.counts_only else None)
        count += 1
        survived += a
        joined += b
        passed += c
    print(args.case, "projections:", count, "all 12 individual columns feasible:", survived,
          "joint assignments:", joined, "admissible 60-row lists:", passed)
