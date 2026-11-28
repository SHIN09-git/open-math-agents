"""Search the full 99-vertex extension. Requires python-sat with MiniCard."""
import argparse
from collections import defaultdict
from itertools import combinations
from pathlib import Path
from threading import Timer
from time import monotonic
import json

from pysat.solvers import Minicard


class Model:
    def __init__(self, size):
        self.size = size
        self.graph = [[False] * size for _ in range(size)]
        self.solver = Minicard()
        self.variables = 0

    def fresh(self):
        self.variables += 1
        return self.variables

    def edge(self, i, j, value):
        assert i != j
        self.graph[i][j] = self.graph[j][i] = value

    def product(self, a, b):
        if a is False or b is False:
            return False
        if a is True:
            return b
        if b is True:
            return a
        t = self.fresh()
        self.solver.add_clause([-t, a])
        self.solver.add_clause([-t, b])
        self.solver.add_clause([t, -a, -b])
        return t

    def equals(self, entries, bound):
        literals = []
        for x in entries:
            if x is True:
                bound -= 1
            elif x is not False:
                literals.append(x)
        if not 0 <= bound <= len(literals):
            self.solver.add_clause([])
            return
        if bound < len(literals):
            self.solver.add_atmost(literals, bound)
        if bound > 0:
            self.solver.add_atmost([-x for x in literals], len(literals) - bound)

    def conway_equations(self, degree):
        for row in self.graph:
            self.equals(row, degree)
        for i, j in combinations(range(self.size), 2):
            terms = [self.graph[i][j]]
            terms.extend(self.product(x, y) for x, y in zip(self.graph[i], self.graph[j]))
            self.equals(terms, 2)

    def solve(self, seconds):
        timer = Timer(seconds, self.solver.interrupt)
        timer.daemon = True
        timer.start()
        try:
            return self.solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel()

    def witness(self, degree):
        positive = {x for x in self.solver.get_model() if x > 0}
        neighbours = [{j for j, v in enumerate(row) if v is True or
                       (type(v) is int and v in positive)} for row in self.graph]
        assert all(len(row) == degree and i not in row for i, row in enumerate(neighbours))
        for i, j in combinations(range(self.size), 2):
            assert (i in neighbours[j]) == (j in neighbours[i])
            assert len(neighbours[i] & neighbours[j]) == 2 - (j in neighbours[i])
        return [sorted(row) for row in neighbours]


def prism_edge(i, j):
    return ((i // 18 == j // 18 and (i - j) % 18 in (1, 17))
            or (i // 18 != j // 18 and i % 18 == j % 18))


def add_row_constraints(model, colors, first_pairs):
    """Choose one surviving six-set for every far vertex and enforce joint quotas."""
    from prism_search import LIMIT, energy, local_data, local_rows

    far_index = {pair: i for i, pair in enumerate(first_pairs, start=39)}
    choices = defaultdict(list)
    covers_pair = defaultdict(list)
    covers_triple = defaultdict(list)
    for row in local_rows(colors):
        if energy(row) > LIMIT:
            continue
        far = far_index[tuple(i for i in row if colors[i] == 0)]
        choose = model.fresh()
        choices[far].append(choose)
        for i in row:
            if colors[i] != 0:
                model.solver.add_clause([-choose, model.graph[far][3 + i]])
        for pair in combinations(row, 2):
            covers_pair[pair].append(choose)
        for triple in combinations(row, 3):
            covers_triple[triple].append(choose)

    for far in range(39, 99):
        model.equals(choices[far], 1)
        model.equals(model.graph[far][39:], 8)
    for i in range(36):
        model.equals(model.graph[3 + i][39:], 10)
    quota, _ = local_data(colors)
    for pair, needed in quota.items():
        model.equals(covers_pair[pair], needed)
    # Two far vertices have at most two common neighbors.
    for rows in covers_triple.values():
        if len(rows) > 1:
            model.solver.add_atmost(rows, 1)


def prism_model(top, bottom, use_local_bounds=False):
    m = Model(99)
    colors = list(map(int, top * 3 + bottom * 3))
    for i, j in combinations(range(3), 2):
        m.edge(i, j, True)
    for i in range(36):
        m.edge(colors[i], 3+i, True)
    for i, j in combinations(range(36), 2):
        m.edge(3+i, 3+j, prism_edge(i, j))
    # Each nonmate pair in fiber 0 already has the anchor as a common neighbor.
    # Its unique other common neighbor is far. Every far point sees two in this fiber.
    pairs = [(i, j) for i, j in combinations(range(36), 2)
             if colors[i] == colors[j] == 0 and not prism_edge(i, j)]
    assert len(pairs) == 60
    for far, pair in enumerate(pairs, start=39):
        for i in range(36):
            value = i in pair if colors[i] == 0 else m.fresh()
            m.edge(far, 3+i, value)
        for color in (1, 2):
            m.equals([m.graph[far][3+i] for i in range(36) if colors[i] == color], 2)
    for i, j in combinations(range(39, 99), 2):
        m.edge(i, j, m.fresh())
    if use_local_bounds:
        add_row_constraints(m, colors, pairs)
    m.conway_equations(14)
    return m


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("case", choices=["A", "B", "control"])
    p.add_argument("--seconds", type=int, default=180)
    p.add_argument("--witness", type=Path)
    p.add_argument("--local-bounds", action="store_true",
                   help="restrict each far vertex to the enumerated rows and enforce their joint counts")
    args = p.parse_args()
    start = monotonic()
    if args.case == "control":
        m = Model(9)
        for i, j in combinations(range(9), 2):
            m.edge(i, j, m.fresh())
        m.conway_equations(4)
    else:
        top, bottom = {"A": ("001122","122001"), "B": ("001221","221001")}[args.case]
        m = prism_model(top, bottom, args.local_bounds)
    print(args.case, "vertices", m.size, "variables", m.variables, flush=True)
    result = m.solve(args.seconds)
    print(args.case, {True:"SAT",False:"UNSAT",None:"UNKNOWN"}[result],
          "elapsed", round(monotonic()-start, 1), m.solver.accum_stats(), flush=True)
    if result is True:
        graph = m.witness(4 if args.case == "control" else 14)
        print("All degrees and common-neighbor counts checked.", flush=True)
        if args.witness:
            args.witness.write_text(json.dumps(graph), encoding="utf-8")
