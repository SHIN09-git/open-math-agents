"""Integer weights used in the two point tests. Python 3.10+, standard library."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "gap"))
from check import nine
from audit import PAIRS, V, neighbours, require


def rows(name):
    for line in (HERE / name).read_text(encoding="ascii").splitlines():
        yield tuple(map(int, line.split()))


def tables():
    header, *rates = rows("rates.txt")
    unit, target = header
    require(unit > 0 > target and [r[0] for r in rates] == list(range(5)), "rates")
    require(rates[0][1] == 0 and rates[1][1] % 3 == 0, "low-degree charge")
    flags = {}
    caps = {}
    for d, f, w in rows("fees.txt"):
        require((d, f) not in flags and 2 <= d <= 4, "duplicate or bad flag")
        flags[d, f] = w
        h = (d, f//100000, -1 if f % 1000 == 999 else (f % 1000)//100)
        caps[h] = max(caps.get(h, w), w)
    return unit, target, rates, flags, caps


UNIT, TARGET, RATES, FEES, CAPS = tables()


class Point:
    def __init__(self, graph):
        self.adj = neighbours(graph)
        self.d = tuple(map(len, self.adj))
        self.o = self.d.index(0) if 0 in self.d else -1
        self.cross = sum(set(e).isdisjoint(f) for i, e in enumerate(graph) for f in graph[:i])

    def price(self, i):
        """Maximize the adjusted score over the possible opposite labels."""
        _, u, mu, marked, one, other = RATES[self.d[i]]
        bias = tuple(marked if j == self.o else (other, one, 0, 0, 0)[self.d[j]] for j in V)

        def weight(j, k):
            if j == k:
                return max(mu*(o-int(j == self.o))-2*u*o*int(j == self.o) for o in (0, 1))
            a = int(k in self.adj[j])
            r = min(2, self.d[j]-a)
            s = min(2, self.d[k]-a)
            z = int(j == self.o) + int(k == self.o)
            return max(UNIT*(min(r, t)+min(s, t)) + 2*b - u*o*z
                       for t, b, o in ((0, marked, 1), (0, other, 0), (1, one, 0), (2, 0, 0))) \
                - bias[j] - bias[k]

        return weight

    def cap(self, i, b, z):
        if self.d[i] < 2:
            return 8*RATES[self.d[i]][1]//3 if self.o >= 0 else 0
        return CAPS.get((self.d[i], b, z if self.o >= 0 else -1))
