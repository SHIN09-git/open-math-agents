"""Search coloring B from an empty selection with exact pair counts. Requires OR-Tools."""
import argparse
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path
from time import monotonic

from b_fresh_verify import SEED, images, read_packing, verify, verify_overlap
from b_neighborhoods import COLOR, QUOTA, forced_conflicts, pair_options
from prism_search import LIMIT, NBR, energy, local_rows


HERE = Path(__file__).resolve().parent


def rows_and_overlap(certificate, extra_overlap):
    old = read_packing(HERE / "b-six-packing.json")
    excluded = set(images(SEED))
    if certificate is not None:
        excluded |= verify(certificate)
    rows = [r for r in local_rows(COLOR) if energy(r) <= LIMIT and r not in excluded]
    assert len(rows) + len(excluded) == 28416
    index = {r: i for i, r in enumerate(rows)}
    limits = [(old, 28)]
    if extra_overlap:
        limits.extend((read_packing(p), cap) for p, cap in verify_overlap(extra_overlap))
    cuts = {}
    for pack, cap in limits:
        for transformed in zip(*(images(r) for r in pack)):
            coords = tuple(sorted(index[r] for r in transformed if r in index))
            cuts[coords] = min(cuts.get(coords, cap), cap)
    assert cuts[tuple(sorted(index[r] for r in old if r in index))] <= 28
    return rows, sorted(cuts.items())


def exactly(m, values, needed):
    if needed == 1:
        m.add_exactly_one(values)
    else:
        m.add(sum(values) == needed)


def shift_point(i, swap):
    return 18 * ((i // 18 + swap) % 2) + (i + 3) % 18


def shifted_row(row, swap):
    return tuple(sorted(shift_point(i, swap) for i in row))


def require_change(m, cells, move):
    unvisited = set(cells)
    mixed = []
    while unvisited:
        start = min(unvisited)
        orbit = []
        key = start
        while key in unvisited:
            unvisited.remove(key)
            orbit.append(cells[key])
            key = move(key)
        assert key == start
        if len(orbit) > 1:
            witness = m.new_bool_var("")
            total = sum(orbit)
            m.add(total >= 1).only_enforce_if(witness)
            m.add(total < len(orbit)).only_enforce_if(witness)
            mixed.append(witness)
    m.add_bool_or(mixed)
    return len(mixed)


def require_broken_symmetries(m, membership_terms):
    """Each color-1 pair anchors exactly one row; its other four vertices identify it."""
    cells = {}
    for key, terms in membership_terms.items():
        cell = m.new_bool_var("")
        m.add(sum(terms) == cell)
        cells[key] = cell
    sizes = []
    for swap in (False, True):
        sizes.append(require_change(m, cells, lambda item: (shifted_row(item[0], swap),
                                                            shift_point(item[1], swap))))
    return len(cells), sizes


def complete_edges(rows, seconds, path):
    """Solve the near/far and far/far equations for a fixed 60-row selection."""
    from ortools.sat.python import cp_model
    assert len(rows) == 60
    m = cp_model.CpModel()
    edge = [[0] * 60 for _ in rows]
    for k, l in combinations(range(60), 2):
        allowed = pair_options(rows[k], rows[l])
        assert allowed
        edge[k][l] = edge[l][k] = int(allowed[0]) if len(allowed) == 1 else m.new_bool_var("")
    for k, row in enumerate(rows):
        m.add(sum(edge[k]) == 8)
        for i in range(36):
            m.add(sum(edge[k][l] for l, other in enumerate(rows) if i in other)
                  == 2 - int(i in row) - len(NBR[i].intersection(row)))
    for k, l in combinations(range(60), 2):
        common = []
        for a, b in zip(edge[k], edge[l]):
            if type(a) is int:
                if a: common.append(b)
            elif type(b) is int:
                if b: common.append(a)
            else:
                both = m.new_bool_var("")
                m.add_multiplication_equality(both, [a, b])
                common.append(both)
        m.add(sum(common) + edge[k][l] == 2 - len(set(rows[k]).intersection(rows[l])))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_search_workers = 2
    status = solver.solve(m)
    if status in (cp_model.FEASIBLE, cp_model.OPTIMAL):
        graph = [set() for _ in range(99)]
        def connect(i, j):
            graph[i].add(j)
            graph[j].add(i)
        for i, j in combinations(range(3), 2): connect(i, j)
        for i, c in enumerate(COLOR):
            connect(c, 3 + i)
            for j in NBR[i]: connect(3 + i, 3 + j)
        for k, row in enumerate(rows):
            for i in row: connect(39 + k, 3 + i)
        for k, l in combinations(range(60), 2):
            if solver.value(edge[k][l]): connect(39 + k, 39 + l)
        assert all(len(row) == 14 and i not in row for i, row in enumerate(graph))
        assert all(sum(j >= 39 for j in graph[i]) == 8 for i in range(39, 99))
        assert all(len(graph[i] & graph[j]) == 2 - int(j in graph[i]) for i, j in combinations(range(99), 2))
        path.write_text(json.dumps([sorted(r) for r in graph]), encoding="utf-8")
    return status


def search(seconds, edge_seconds, output, certificate, workers, extra_overlap,
           break_sixfold=False, break_projection=False):
    from ortools.sat.python import cp_model
    rows, cuts = rows_and_overlap(certificate, extra_overlap)
    m = cp_model.CpModel()
    x = [m.new_bool_var("") for _ in rows]
    by_pair, by_triple = defaultdict(list), defaultdict(list)
    projected = {p: defaultdict(list) for p in combinations(range(3), 2)}
    for k, row in enumerate(rows):
        parts = [tuple(i for i in row if COLOR[i] == color) for color in range(3)]
        for p in parts: by_pair[p].append(x[k])
        for t in combinations(row, 3): by_triple[t].append(x[k])
        for c, d in projected: projected[c, d][(parts[c], parts[d])].append(x[k])
    for p, q in QUOTA.items():
        if COLOR[p[0]] == COLOR[p[1]]: exactly(m, by_pair[p], q)
    membership = defaultdict(list)
    quad_vars = {}
    for (c, d), options in projected.items():
        cross, slots = defaultdict(list), defaultdict(list)
        for (first, second), candidates in options.items():
            y = m.new_bool_var("")
            m.add(sum(candidates) == y)
            slots[first].append(y)
            slots[second].append(y)
            if break_sixfold and 1 in (c, d):
                anchor, other = (first, second) if c == 1 else (second, first)
                for i in other:
                    membership[anchor, i].append(y)
            if break_projection and (c, d) == (0, 2):
                quad_vars[tuple(sorted(first + second))] = y
            for i in first:
                for j in second: cross[tuple(sorted((i, j)))].append(y)
        for choices in slots.values(): m.add_exactly_one(choices)
        for (i, j), q in QUOTA.items():
            if {COLOR[i], COLOR[j]} == {c, d}: exactly(m, cross[i, j], q)
    for values in by_triple.values():
        if len(values) > 1: m.add_at_most_one(values)
    for cut, cap in cuts: m.add(sum(x[k] for k in cut) <= cap)
    if break_sixfold:
        cells, mixed = require_broken_symmetries(m, membership)
        print("asymmetry conditions: incidence cells", cells, "orbits per motion", mixed, flush=True)
    if break_projection:
        counts = [require_change(m, quad_vars, lambda q: shifted_row(q, swap)) for swap in (False, True)]
        print("asymmetry conditions on colors 0 and 2:", len(quad_vars), "four-point sets,", counts,
              "orbits per motion", flush=True)
    output.mkdir(parents=True, exist_ok=True)
    print(f"{len(rows)} candidates, 630 exact pair counts, {len(cuts)} overlap bounds, "
          f"{sum(map(len, projected.values()))} two-color projections", flush=True)
    deadline = monotonic() + seconds
    rejected = 0
    while monotonic() < deadline:
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = max(0.01, deadline - monotonic())
        solver.parameters.num_search_workers = workers
        solver.parameters.random_seed = 92173
        solver.parameters.cp_model_probing_level = 0
        solver.parameters.symmetry_level = 0
        status = solver.solve(m)
        print("row solver", solver.status_name(status), "branches", solver.num_branches,
              "conflicts", solver.num_conflicts, "seconds", round(solver.wall_time, 1), flush=True)
        if status not in (cp_model.FEASIBLE, cp_model.OPTIMAL): return
        selected = [k for k, v in enumerate(x) if solver.boolean_value(v)]
        current = [rows[k] for k in selected]
        assert len(selected) == 60
        assert all(sum(i in r and j in r for r in current) == q for (i, j), q in QUOTA.items())
        assert all(len(set(cut).intersection(selected)) <= cap for cut, cap in cuts)
        if break_sixfold or break_projection:
            for swap in (False, True):
                assert {shifted_row(r, swap) for r in current} != set(current)
        if break_projection:
            quads = {tuple(i for i in r if COLOR[i] != 1) for r in current}
            assert all({shifted_row(q, swap) for q in quads} != quads for swap in (False, True))
        conflicts, _ = forced_conflicts(current)
        if conflicts:
            for support in conflicts: m.add_bool_or([x[selected[k]].Not() for k in support])
            rejected += 1
            continue
        (output / f"rows-{rejected}.json").write_text(json.dumps(current), encoding="utf-8")
        extension = complete_edges(current, edge_seconds, output / f"graph-{rejected}.json")
        print("far-edge search", solver.status_name(extension), flush=True)
        if extension != cp_model.INFEASIBLE: return
        m.add_bool_or([x[k].Not() for k in selected])
        rejected += 1


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seconds", type=int, default=600)
    parser.add_argument("--edge-seconds", type=int, default=300)
    parser.add_argument("--workers", type=int, default=2)
    parser.add_argument("--certificates", type=Path, default=HERE / "b-fresh-exclusions.json")
    parser.add_argument("--extra-overlap", type=Path, help="include additional verified overlap bounds")
    parser.add_argument("--break-sixfold", action="store_true", help="require both three-column symmetries to fail")
    parser.add_argument("--break-projection", action="store_true",
                        help="require the projection on colors 0 and 2 to change under each motion")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    search(args.seconds, args.edge_seconds, args.output, args.certificates, args.workers,
           args.extra_overlap, args.break_sixfold, args.break_projection)
