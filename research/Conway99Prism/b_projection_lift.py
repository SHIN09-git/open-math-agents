"""Place color-1 vertices jointly on a fixed asymmetric color-0/color-2 projection."""
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
import argparse
import gzip
import hashlib
import json

from b_asymmetric_projection import finish_projection, mask, overlap_cuts, positions, quota
from b_fresh_search import shifted_row
from b_neighborhoods import COLOR, COLOR_PAIRS, QUOTA, forced_conflicts, verify_packing
from b_projection_groups import KEPT, OMITTED, get_extensions, incompatible_pair, individual_columns


PAIRS = tuple(sorted(COLOR_PAIRS[1]))
PAIR_INDEX = {p: i for i, p in enumerate(PAIRS)}
CONTAINS = {z: mask(i for i, p in enumerate(PAIRS) if z in p) for z in OMITTED}


def complete(quad, pair_id):
    return tuple(sorted(quad + PAIRS[pair_id]))


def projected_ok(quads):
    s = set(quads)
    if len(quads) != 60 or len(s) != 60:
        return False
    if any(len(q) != 4 or tuple(sorted(set(q))) != q or
           any(i not in KEPT for i in q) or sum(COLOR[i] == 0 for i in q) != 2 for q in quads):
        return False
    counts = Counter(p for q in quads for p in combinations(q, 2))
    return (all(counts[p] == QUOTA[p] for p in combinations(KEPT, 2))
            and all({shifted_row(q, swap) for q in quads} != s for swap in (False, True)))


@cache
def cut_domains():
    result = []
    for packing, limit in overlap_cuts():
        grouped = {}
        for row in packing:
            q = tuple(i for i in row if COLOR[i] != 1)
            pair = tuple(i for i in row if COLOR[i] == 1)
            grouped[q] = grouped.get(q, 0) | (1 << PAIR_INDEX[pair])
        result.append((grouped, limit))
    return result


class Lift:
    def __init__(self, quads, extensions):
        self.quads = tuple(sorted(tuple(q) for q in quads))
        assert projected_ok(self.quads)
        self.choices = [extensions[q] for q in self.quads]
        self.domains = tuple(mask(PAIR_INDEX[p] for p in options) for options in self.choices)
        assert all(self.domains)
        self.columns = individual_columns(self.quads, extensions)
        self.caps = [([(k, family[q]) for k, q in enumerate(self.quads) if q in family], limit)
                     for family, limit in cut_domains()]
        self.overlapping = [mask(k for k, q in enumerate(self.quads) if k != i and len(set(q) & set(r)) >= 2)
                            for i, r in enumerate(self.quads)]

    def refine(self, domains, z, rows):
        return tuple(d & (CONTAINS[z] if (rows >> k) & 1 else ~CONTAINS[z]) for k, d in enumerate(domains))

    def caps_ok(self, domains):
        # A row contributes to the lower bound if every remaining choice is in the reference list.
        return all(sum((domains[k] & ~members) == 0 for k, members in subset) <= limit
                   for subset, limit in self.caps)

    def forced(self, domains):
        return [complete(self.quads[k], d.bit_length() - 1) for k, d in enumerate(domains)
                if d.bit_count() == 1]

    def partial_ok(self, domains):
        if not all(domains) or not self.caps_ok(domains):
            return False
        fixed = self.forced(domains)
        # The fixed part must satisfy the same joint tests as a full selection.
        counts = Counter(p for r in fixed for p in combinations(r, 2))
        if any(n > QUOTA[p] for p, n in counts.items()):
            return False
        return not forced_conflicts(fixed)[0]

    def possible_columns(self):
        # With the same color-1 vertex already present, two rows may share at most one more prism point.
        return {z: [s for s in masks if not any(s & self.overlapping[k] for k in positions(s))]
                for z, masks in self.columns.items()}

    def record(self, assigned):
        return {"omitted_color": 1, "projection": self.quads,
                "columns": {str(z): list(positions(rows)) for z, rows in sorted(assigned.items())}}

    def best(self, minimum=0):
        """Return a witness at or above minimum, maximizing the number of whole color-1 columns."""
        options = self.possible_columns()
        order = sorted((z for z in OMITTED if options[z]), key=lambda z: len(options[z]))
        best = minimum - 1
        witness = None
        assigned = {}

        def visit(i, domains):
            nonlocal best, witness
            count = len(assigned)
            if count > best:
                if not self.partial_ok(domains):
                    return
                best = count
                witness = self.record(assigned)
            if count + len(order) - i <= best or i == len(order):
                return
            z = order[i]
            for rows in options[z]:
                if any((rows & other).bit_count() != quota(z, y) for y, other in assigned.items()):
                    continue
                updated = self.refine(domains, z, rows)
                if all(updated) and self.caps_ok(updated):
                    assigned[z] = rows
                    visit(i + 1, updated)
                    del assigned[z]
            visit(i + 1, domains)

        visit(0, self.domains)
        return witness


def verify_record(record, extensions, verbose=True):
    """Recheck a partial witness directly against the prism quotas and six-point row domains."""
    assert record["omitted_color"] == 1
    quads = tuple(tuple(q) for q in record["projection"])
    assert projected_ok(quads)
    columns = {int(z): set(v) for z, v in record["columns"].items()}
    assert all(z in OMITTED and len(v) == len(record["columns"][str(z)]) == 10 and all(0 <= k < 60 for k in v)
               for z, v in columns.items())
    for z, cells in columns.items():
        assert all(sum(i in quads[k] for k in cells) == quota(i, z) for i in KEPT)
    assert all(len(columns[z] & columns[y]) == quota(z, y) for z, y in combinations(columns, 2))
    options = []
    explicitly_filled = 0
    for k, q in enumerate(quads):
        placed = {z for z, cells in columns.items() if k in cells}
        explicitly_filled += len(placed) == 2
        domain = {tuple(sorted(q + pair)) for pair in extensions[q] if set(pair) & columns.keys() == placed}
        assert domain
        options.append(domain)
    # Check every pair of partially specified rows already sharing a placed vertex.
    for i, j in combinations(range(60), 2):
        overlap = len(set(quads[i]) & set(quads[j])) + sum(i in cells and j in cells for cells in columns.values())
        assert overlap <= 2
    assert all(sum(d <= old for d in options) <= cap for old, cap in overlap_cuts())
    forced = [next(iter(d)) for d in options if len(d) == 1]
    counts = Counter(p for r in forced for p in combinations(r, 2))
    assert all(n <= QUOTA[p] for p, n in counts.items()) and not forced_conflicts(forced)[0]
    if verbose:
        print("placed vertices:", sorted(columns), "assigned incidences:", 10 * len(columns))
        print("rows with both color-1 vertices explicitly placed:", explicitly_filled,
              "rows with a unique surviving six-point neighborhood:", len(forced))
        for g in (False, True):
            print("swap rings:", g, "number of projected rows mapped outside:",
                  sum(shifted_row(q, g) not in set(quads) for q in quads))
    return forced


def save_if_complete(record, extensions, output, edge_seconds):
    if len(record["columns"]) != 12:
        return
    rows = verify_record(record, extensions)
    assert len(rows) == 60
    output.mkdir(exist_ok=True, parents=True)
    data = json.dumps(sorted(rows))
    label = hashlib.sha256(data.encode()).hexdigest()[:16]
    path = output / (label + "-rows.json")
    path.write_text(data, encoding="utf-8")
    verify_packing(path)
    from b_fresh_search import complete_edges
    from ortools.sat.python import cp_model
    result = complete_edges(rows, edge_seconds, output / (label + "-graph.json"))
    print("far-edge search:", cp_model.CpSolver().status_name(result), flush=True)


def replay_patterns(files, extensions, output, edge_seconds):
    table = sorted(extensions)
    cuts = overlap_cuts()
    totals = Counter()
    seen = set()

    def solve_edges(path):
        from b_fresh_search import complete_edges
        rows = verify_packing(path)
        complete_edges(rows, edge_seconds, output / (path.stem + "-graph.json"))

    for path in files:
        reader = gzip.open if path.suffix == ".gz" else open
        with reader(path, "rt", encoding="ascii") as stream:
            for line in stream:
                if not line.strip():
                    continue
                ids = tuple(sorted(map(int, line.split())))
                if ids in seen:
                    continue
                assert len(ids) == len(set(ids)) == 60 and 0 <= ids[0] and ids[-1] < len(table)
                seen.add(ids)
                quads = [table[k] for k in ids]
                assert projected_ok(quads)
                columns = individual_columns(quads, extensions)
                if not all(columns.values()):
                    totals["empty individual column"] += 1
                    continue
                totals["all individually feasible"] += 1
                if incompatible_pair(columns):
                    totals["incompatible pair"] += 1
                    continue
                _, joint, valid = finish_projection(quads, 1, extensions, cuts, output, on_solution=solve_edges)
                totals["joint assignments"] += joint
                totals["admissible lists"] += valid
    print("distinct asymmetric projections:", len(seen), dict(totals))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path, nargs="?")
    parser.add_argument("--patterns", type=Path, nargs="+", help="replay strict quad IDs from the C++ search")
    parser.add_argument("--output", type=Path, default=Path("projection-solutions"))
    parser.add_argument("--edge-seconds", type=float, default=1800)
    parser.add_argument("--optimize", action="store_true", help="prove the column maximum for this fixed projection")
    args = parser.parse_args()
    if bool(args.certificate) == bool(args.patterns):
        parser.error("give one certificate or --patterns with one or more lists")
    extensions = get_extensions(strict=True)
    if args.patterns:
        replay_patterns(args.patterns, extensions, args.output, args.edge_seconds)
        raise SystemExit(0)
    record = json.loads(args.certificate.read_text(encoding="utf-8"))
    verify_record(record, extensions)
    print("individually placeable color-1 vertices:", sum(map(bool, individual_columns(
        [tuple(q) for q in record["projection"]], extensions).values())))
    if args.optimize:
        result = Lift(record["projection"], extensions).best()
        assert result is not None
        print("maximum under the partial-placement checks:", len(result["columns"]))
