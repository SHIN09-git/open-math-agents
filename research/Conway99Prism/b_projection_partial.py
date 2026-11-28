"""Fill further incidences after fixing complete color-1 columns on a valid projection."""
import argparse
import json
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
from random import Random
from time import monotonic

from b_asymmetric_projection import overlap_cuts
from b_neighborhoods import COLOR, QUOTA, forced_conflicts, pair_options
from b_projection_groups import get_extensions
from b_projection_lift import verify_record


def row_states(record, extensions):
    verify_record(record, extensions, False)
    columns = {int(z): set(rows) for z, rows in record["columns"].items()}
    states = []
    for i, raw in enumerate(record["projection"]):
        q = tuple(raw)
        placed = {z for z, cells in columns.items() if i in cells}
        choices = [frozenset(p) for p in extensions[q] if set(p) & columns.keys() == placed]
        partials = {tuple(sorted(placed | set(extra))) for p in choices for n in (0, 1, 2)
                    for extra in combinations(p - placed, n)}
        options = {}
        for points in sorted(partials):
            possible = {tuple(sorted(q + tuple(p))) for p in choices if set(points) <= p}
            row = next(iter(possible)) if len(possible) == 1 else tuple(sorted(q + points))
            options[row] = possible
        states.append(options)
    return states


def verify_layout(record, extensions, layout):
    states = row_states(record, extensions)
    rows = [tuple(r) for r in layout]
    assert len(rows) == len(states) == 60 and all(r in s for r, s in zip(rows, states))
    used = Counter(p for r in rows for p in combinations(r, 2))
    assert all(v <= QUOTA[p] for p, v in used.items())
    assert all(sum(z in r for r in rows) <= 10 for z in range(36))
    assert all(len(set(a) & set(b)) <= 2 for a, b in combinations(rows, 2))
    assert all(sum(s[r] <= old for s, r in zip(states, rows)) <= limit for old, limit in overlap_cuts())
    assert not forced_conflicts(rows)[0]
    total = sum(len(r) - 4 for r in rows)
    print("third-color incidences", total, "rows by length", dict(sorted(Counter(map(len, rows)).items())),
          "fully assigned vertices", sorted(map(int, record["columns"])), flush=True)
    return total


def optimize(record, extensions, output, seconds, seed, fixed_count=0):
    from ortools.sat.python import cp_model
    states = row_states(record, extensions)
    columns = set(map(int, record["columns"]))
    model = cp_model.CpModel()
    caps = overlap_cuts()
    by_vertex, by_pair, triples = defaultdict(list), defaultdict(list), defaultdict(list)
    by_cut = [[] for _ in caps]
    choices, full = [], []
    objective = []
    for index, states_here in enumerate(states):
        local = {}
        for row, domain in sorted(states_here.items()):
            x = model.new_bool_var("")
            local[row] = x
            objective.append((61 * (len(row) - 4) + int(len(row) == 6)) * x)
            if len(row) == 6:
                full.append((index, row, x))
            for i in row:
                if COLOR[i] == 1:
                    by_vertex[i].append(x)
            for p in combinations(row, 2):
                if any(COLOR[i] == 1 for i in p):
                    by_pair[p].append(x)
            for p in combinations(row, 3):
                if any(COLOR[i] == 1 for i in p):
                    triples[p].append(x)
            for j, (old, _) in enumerate(caps):
                if domain <= old:
                    by_cut[j].append(x)
        model.add_exactly_one(local.values())
        choices.append(local)
    for z, vs in by_vertex.items():
        model.add(sum(vs) <= (10 if z in columns else 9))
    for p, vs in by_pair.items():
        model.add(sum(vs) <= QUOTA[p])
    for vs in triples.values():
        if len(vs) > 1:
            model.add_at_most_one(vs)
    for vs, (_, cap) in zip(by_cut, caps):
        if len(vs) > cap:
            model.add(sum(vs) <= cap)
    for (i, r, x), (j, s, y) in combinations(full, 2):
        if i != j and not pair_options(r, s):
            model.add_bool_or([x.Not(), y.Not()])
    model.maximize(sum(objective))
    if "partial_rows" in record:
        incumbent = [tuple(r) for r in record["partial_rows"]]
        verify_layout(record, extensions, incumbent)
        for states_here, row in zip(choices, incumbent):
            for candidate, x in states_here.items():
                model.add_hint(x, int(candidate == row))
        for index in Random(seed).sample(range(len(incumbent)), fixed_count):
            model.add(choices[index][incumbent[index]] == 1)
        model.add(sum(objective) >= sum(61 * (len(r) - 4) + int(len(r) == 6) for r in incumbent))
    start = monotonic()
    best = -1
    base = [min(s, key=len) for s in states]
    cuts_seen = set()

    class Observe(cp_model.CpSolverSolutionCallback):
        def __init__(self):
            super().__init__()
            self.cuts = {}

        def on_solution_callback(self):
            nonlocal best
            rows = [next(r for r, x in s.items() if self.value(x)) for s in choices]
            bad, _ = forced_conflicts(rows)
            for support in bad:
                vs = [choices[k][rows[k]] for k in support]
                key = tuple(sorted(x.index for x in vs))
                if key not in cuts_seen:
                    self.cuts[key] = vs
            while bad:
                tally = Counter(k for conflict in bad for k in conflict if rows[k] != base[k])
                assert tally
                k = tally.most_common(1)[0][0]
                rows[k] = base[k]
                bad, _ = forced_conflicts(rows)
            score = sum(61 * (len(r) - 4) + int(len(r) == 6) for r in rows)
            if score > best:
                verify_layout(record, extensions, rows)
                best = score
                result = dict(record, partial_rows=rows)
                output.write_text(json.dumps(result, separators=(",", ":")) + "\n", encoding="utf-8")
            if len(self.cuts) >= 25:
                self.stop_search()

    while monotonic() - start < seconds:
        solver = cp_model.CpSolver()
        solver.parameters.random_seed = seed
        solver.parameters.num_search_workers = 1
        solver.parameters.max_time_in_seconds = max(0.1, seconds - (monotonic() - start))
        watcher = Observe()
        status = solver.solve(model, watcher)
        for key, vs in watcher.cuts.items():
            model.add_bool_or([x.Not() for x in vs])
            cuts_seen.add(key)
        if not watcher.cuts:
            print("solver status", solver.status_name(status), "seconds", round(monotonic() - start, 1))
            break


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("certificate", type=Path)
    cli.add_argument("--output", type=Path, help="search for additional incidences and save the best layout")
    cli.add_argument("--seconds", type=int, default=300)
    cli.add_argument("--seed", type=int, default=3501)
    cli.add_argument("--fixed-rows", type=int, choices=range(61), metavar="0..60", default=0,
                     help="keep this many rows of an input partial layout while improving the others")
    args = cli.parse_args()
    rec = json.loads(args.certificate.read_text(encoding="utf-8"))
    ext = get_extensions(True)
    if args.output:
        if args.fixed_rows and "partial_rows" not in rec:
            cli.error("--fixed-rows needs an input with partial_rows")
        optimize(rec, ext, args.output, args.seconds, args.seed, args.fixed_rows)
    else:
        verify_layout(rec, ext, rec["partial_rows"])
