"""Integer certificates for grid106.md. Run density/opposite.py separately first."""
from collections import Counter
from dataclasses import dataclass
from itertools import combinations_with_replacement as multisets, product
from math import comb, factorial, prod
from pathlib import Path

from double_hits import PAIRS, realizations

DEGREES = (1, 2, 3, 4, 6)
DATA = Path(__file__).with_name("grid106")


def u(d):
    return 12 - 2*d


def orders(seq):
    return factorial(len(seq)) // prod(factorial(n) for n in Counter(seq).values())


@dataclass
class Certificate:
    name: str
    alpha: int
    beta: int
    b: int
    c: int
    rho: int
    sigma: int
    joint: int
    z: dict
    improved: bool

    def __post_init__(self):
        if min(self.b, self.c, self.rho, self.sigma) < 0 or self.z[2] != self.b:
            raise ValueError("coefficients")
        if not all(0 <= self.z[i] <= self.b + self.c for i in DEGREES):
            raise ValueError("line coefficients")
        self.cells = {}
        for line in (DATA / (self.name + "_cells.txt")).read_text("ascii").splitlines():
            i, j, *w = map(int, line.split())
            if (i, j) in self.cells or len(w) != 11:
                raise ValueError(line)
            self.cells[i, j] = w
        if set(self.cells) != set(multisets(DEGREES, 2)):
            raise ValueError("cell keys")
        self.tips = {}
        for line in (DATA / (self.name + "_tips.txt")).read_text("ascii").splitlines():
            a, b, *numbers = line.split()
            rows, cols = tuple(map(int, a)), tuple(map(int, b))
            side, own, across, price = map(int, numbers)
            key = rows, cols, side, own, across
            if key in self.tips or price <= 0:
                raise ValueError(line)
            self.tips[key] = price
        self.used = set()

    def point_slack(self, d, edges, phi, common):
        e = len(edges)
        count = common - int(self.improved and d == (2, 2, 2, 2, 4, 4, 6))
        w = 0
        for i, j in edges:
            k = e + 1 - d[i] - d[j]
            if not 0 <= k <= 10:
                raise ValueError("crossing count")
            w += self.cells[d[i], d[j]][k]
        r = d.count(6)
        lhs = (self.alpha*e + self.b*phi + self.c*(phi - 4*d.count(2) + 2*count)
               + (self.rho - self.sigma)*r - self.joint*(r == 2) - w)
        return self.beta - lhs

    def grid_slack(self, rows, cols):
        def tip(side, own, across):
            key = rows, cols, side, own, across
            if key in self.tips:
                self.used.add(key)
            return self.tips.get(key, 0)

        red = sum(s.count(6) for s in (rows, cols) if s.count(6) >= 2)
        rhs = 3*self.rho*red + sum(self.z[d]*(3*min(2, d)*u(d)//d) for d in rows+cols)
        lhs = 0
        for i, j in product(rows, cols):
            lhs += tip(0, i, j)*u(i) + tip(1, j, i)*u(j)
            w = self.cells[tuple(sorted((i, j)))]
            best = w[0]
            # At fixed k all crossings can be put in the better permitted
            # direction for this upper bound. A red target forbids a direction.
            for side, (group, own, across) in enumerate(((rows, i, j), (cols, j, i))):
                targets = list(group)
                targets.remove(own)
                if 6 in targets:
                    continue
                gain = sum(self.z[d] - tip(side, d, across) for d in targets)
                best = max(best, max(t + k*gain for k, t in enumerate(w)))
            lhs += best
        return rhs - lhs


def points(certs):
    fixed = 0
    hist = {t.name: Counter() for t in certs}
    by_red = {}
    for d in multisets((0,) + DEGREES, 7):
        if sum(d) % 2:
            continue
        e = sum(d) // 2
        phi = sum(min(2, i)*u(i) for i in d) - 4*(comb(e, 2) - sum(comb(i, 2) for i in d))
        size = orders(d)
        for edges in realizations(d):
            adj = [set() for i in d]
            for i, j in edges:
                adj[i].add(j)
                adj[j].add(i)
            missing = [(i, j) for i, j in PAIRS if (i, j) not in edges]
            if any(d[i] == d[j] == 4 and len(adj[i] | adj[j]) != 5 for i, j in missing):
                continue
            common = sum(len(adj[i] & adj[j]) >= 2 for i, j in missing)
            fixed += 1
            for t in certs:
                slack = t.point_slack(d, edges, phi, common)
                if slack < 0:
                    raise ValueError(("point", t.name, d, edges, slack))
                hist[t.name][slack] += size
                if t.name == 'small':
                    r = d.count(6)
                    score = t.sigma*r + t.joint*(r == 2) - slack
                    by_red[r] = max(by_red.get(r, score), score)
    if fixed != 11657:
        raise ValueError(fixed)
    print("Point graphs with degrees in fixed order:", fixed)
    print("S: maximum excess before red correction:", dict(sorted(by_red.items())))
    for name, h in hist.items():
        print(name, "labeled points / minimum slack / tight:", sum(h.values()), min(h), h[0])
        if sum(h.values()) != 1106813:
            raise ValueError("point tally")


def grids(certs):
    for t in certs:
        patterns, labeled = Counter(), Counter()
        for rows, cols in multisets(multisets(DEGREES, 3), 2):
            if t.name == "bound" and min(rows.count(6), cols.count(6)) >= 2:
                continue
            slack = t.grid_slack(rows, cols)
            if slack < 0:
                raise ValueError(("grid", t.name, rows, cols, slack))
            patterns[slack] += 1
            labeled[slack] += orders(rows)*orders(cols)*(1 if rows == cols else 2)
        if t.used != set(t.tips):
            raise ValueError(("unused tip prices", set(t.tips) - t.used))
        tally = sum(patterns.values()), sum(labeled.values())
        if tally != ((630, 15625) if t.name == "small" else (615, 15456)):
            raise ValueError(tally)
        print(t.name, "grids / labeled / minimum slack / tight / labeled tight:",
              *tally, min(patterns), patterns[0], labeled[0])


if __name__ == "__main__":
    small = Certificate("small", 80, 768, 2, 2, 0, 40, 32,
                        {1: 2, 2: 2, 3: 0, 4: 0, 6: 0}, False)
    bound = Certificate("bound", 100000, 972693, 1597, 3506, 7840, 0, 0,
                        {1: 5103, 2: 1597, 3: 0, 4: 790, 6: 0}, True)
    points((small, bound))
    grids((small, bound))
    if not (bound.sigma == bound.joint == 0 and 11*bound.beta < 107*bound.alpha):
        raise ArithmeticError("ordinary grids")
    # A point on exactly two red lines uses two incidences and one pair.
    for red in range(7):
        joint = min(3*red//2, comb(red, 2))
        top = 99*small.beta + 3*small.sigma*red + small.joint*joint
        if top//(9*small.alpha) > (105 if red <= 2 else 106 if red < 6 else 107):
            raise ArithmeticError("red-line bound")
    if small.c <= 0 or top != 9*107*small.alpha:
        raise ArithmeticError("exceptional grid")
    # For equality in the exceptional case see the involution in grid106.md.
    if ((90-14) + 4*(9-1)) % 7 == 0:
        raise ArithmeticError("trace obstruction")
    print("At most 105 grids with at most two red lines.")
    print("Ordinary case below 107. Exceptional case at most 107, equality fails the trace test.")
