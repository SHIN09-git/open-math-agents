"""Maximize known third-color incidences of a fixed 60-row B projection using CP-SAT."""
import argparse
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path

from ortools.sat.python import cp_model

from b_neighborhoods import BASE, COLOR, QUOTA, forced_conflicts
from prism_search import LIMIT, energy, local_rows


def optimize(path, output, seconds, workers, minimum_neighbors=4):
    partial = json.loads(path.read_text(encoding="utf-8"))
    base = [tuple(sorted(i for i in row if i in BASE)) for row in partial]
    assert len(set(base)) == len(base) == 60
    assert all(sum(i in row and j in row for row in base) == QUOTA[i, j]
               for i, j in combinations(BASE, 2))
    candidates = defaultdict(dict)
    for row in local_rows(COLOR):
        if energy(row) <= LIMIT:
            four = tuple(i for i in row if COLOR[i] != 1)
            pair = tuple(i for i in row if COLOR[i] == 1)
            candidates[four][pair] = row

    model = cp_model.CpModel()
    singles = defaultdict(list)
    shared = defaultdict(list)
    full_pairs = defaultdict(list)
    complete = []
    full_by_row = {}
    selected = {}
    assignment = {}
    for k, four in enumerate(base):
        pairs = candidates[four]
        missing = sorted({i for pair in pairs for i in pair})
        assignment[k] = {}
        for i in missing:
            var = model.new_bool_var(f"in_{k}_{i}")
            assignment[k][i] = var
            selected[k, i] = var
            singles[i].append(var)
            for j in four:
                shared[tuple(sorted((i,j)))].append(var)
        model.add(sum(assignment[k].values()) <= 2)
        if minimum_neighbors == 5:
            model.add(sum(assignment[k].values()) >= 1)
        completion = []
        for i, j in combinations(missing, 2):
            x, y = assignment[k][i], assignment[k][j]
            if (i, j) not in pairs:
                model.add_bool_or([x.Not(), y.Not()])
                continue
            z = model.new_bool_var(f"both_{k}_{i}_{j}")
            model.add_implication(z, x)
            model.add_implication(z, y)
            model.add_bool_or([x.Not(), y.Not(), z])
            full_pairs[i,j].append(z)
            completion.append((pairs[i,j], z))
            complete.append(z)
        full_by_row[k] = completion

    for variables in singles.values():
        model.add(sum(variables) <= 10)
    for p, variables in list(shared.items()) + list(full_pairs.items()):
        model.add(sum(variables) <= QUOTA[p])
    for k, l in combinations(range(60), 2):
        if len(set(base[k]) & set(base[l])) == 2:
            for i in assignment[k].keys() & assignment[l].keys():
                model.add_bool_or([assignment[k][i].Not(), assignment[l][i].Not()])

    if any(len(r) > 4 for r in partial):
        for (k, i), variable in selected.items():
            model.add_hint(variable, int(i in partial[k]))
        for k, choices in full_by_row.items():
            for r, variable in choices:
                model.add_hint(variable, int(tuple(partial[k]) == r))

    # Add the exact two-point matrix inequalities lazily on full six-neighborhoods.
    # The primary objective counts incidences. The secondary objective counts full rows.
    model.maximize(61 * sum(selected.values()) + sum(complete))
    import time
    start = time.monotonic()
    seen_cuts = set()
    best = -1
    class Witness(cp_model.CpSolverSolutionCallback):
        def __init__(self):
            super().__init__()
            self.cuts = []
        def on_solution_callback(self):
            nonlocal best
            rows = [tuple(sorted(four + tuple(i for i, v in assignment[k].items() if self.value(v))))
                    for k, four in enumerate(base)]
            completed = {k: v for k, choices in full_by_row.items() for _, v in choices if self.value(v)}
            bad, _ = forced_conflicts(rows)
            for support in bad:
                variables = [completed[k] for k in support]
                key = tuple(sorted(v.index for v in variables))
                if key not in seen_cuts:
                    self.cuts.append((key, variables))
            # A certified incumbent can also be obtained by deleting one incidence
            # at conflicted full rows. All upper quotas survive this deletion.
            exact = [list(row) for row in rows]
            conflicts = bad
            while conflicts:
                degree = defaultdict(int)
                for support in conflicts:
                    for k in support:
                        degree[k] += 1
                k = max(degree, key=degree.get)
                exact[k].remove(next(i for i in reversed(exact[k]) if COLOR[i]==1))
                conflicts, _ = forced_conflicts([tuple(r) for r in exact])
            extras = sum(len(r)-4 for r in exact)
            full = sum(len(r)==6 for r in exact)
            score = 61*extras + full
            if score > best:
                best=score
                output.write_text(json.dumps(exact),encoding="utf-8")
                print("verified incumbent",extras,"third-color incidences",full,"complete rows",flush=True)
            if len(self.cuts)>160:
                self.stop_search()
    while time.monotonic()-start<seconds:
        solver=cp_model.CpSolver()
        solver.parameters.max_time_in_seconds=max(1,seconds-time.monotonic()+start)
        solver.parameters.num_search_workers=workers
        witness=Witness()
        status=solver.solve(model,witness)
        for key, variables in witness.cuts:
            if key not in seen_cuts:
                model.add_bool_or([v.Not() for v in variables])
                seen_cuts.add(key)
        if not witness.cuts:
            print("status",solver.status_name(status),"bound",solver.best_objective_bound,flush=True)
            break


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("projection",type=Path)
    parser.add_argument("output",type=Path)
    parser.add_argument("--seconds",type=int,default=240)
    parser.add_argument("--workers",type=int,default=2)
    parser.add_argument("--minimum-neighbors", type=int, choices=(4, 5), default=4)
    args=parser.parse_args()
    optimize(args.projection,args.output,args.seconds,args.workers,args.minimum_neighbors)

