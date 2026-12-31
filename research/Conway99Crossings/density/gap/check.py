"""Census, the three-fibre inequality, and the eight-grid calculation.

Run with Python 3.10+. No third-party packages. All scores are multiplied
by 24. Use --list to output just the ten inputs for gap.cpp.
"""
from collections import Counter
from itertools import permutations
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "squares"))
from audit import (PAIRS, V, census, forbidden_pair, mask, matchings,
                   neighbours, require)

RATE = (0, 24, 6, 24, 0)
SCALE = 24


def mates(n):
    """Mate involutions on n points, without permuting the pairs."""
    p = [None]*n

    def rec():
        if None not in p:
            yield tuple(p)
            return
        i = p.index(None)
        for j in range(i+1, n):
            if p[j] is None:
                p[i], p[j] = j, i
                yield from rec()
                p[i] = p[j] = None

    yield from rec()


def line_check(r):
    """Trivialize AB and AC. BC is an arbitrary permutation w."""
    n = 2*r
    x = tuple(range(n))
    first = tuple(i ^ 1 for i in x)
    options = tuple(mates(n))
    seen = viable = 0
    exceptional = Counter()
    for w in permutations(x):
        inv = tuple(w.index(k) for k in x)
        forward, backward = (x, w, x), (x, x, inv)
        for second in options:
            for third in options:
                seen += 1
                match = (first, second, third)
                stats = []
                valid = True
                for k, m in enumerate(match):
                    a, b, h = 0, 0, 0
                    f, g = forward[k], backward[k]
                    for i, j in enumerate(m):
                        if i > j:
                            continue
                        # The three kinds of internal edges in the four corners.
                        same = int(match[(k+1) % 3][f[i]] == f[j])
                        same += int(match[(k-1) % 3][g[i]] == g[j])
                        fixed = int(w[i] == i) + int(w[j] == j)
                        diagonal = int(w[i] == j) + int(w[j] == i)
                        if same + fixed + diagonal > 2 or diagonal and same + fixed:
                            valid = False
                        a += fixed
                        b += same
                        h += diagonal
                    stats.append((a, b, h))
                if not valid:
                    continue
                viable += 1
                if r == 3:
                    nbad = stats.count((0, 2, 2))
                    require(nbad <= 1, "two exceptional degree-three flags")
                    exceptional[nbad] += 1
                else:
                    hs = [t[2] for t in stats]
                    require(hs.count(0) >= 2*hs.count(4), "degree-four correction")
                    exceptional[hs.count(4)] += 1
    require(seen == (216 if r == 2 else 162000), "matching census")
    print("base degree", 6-r, "trials", seen, "admissible", viable,
          "exception counts", sorted(exceptional.items()))


def code(edges):
    return "".join(str(i)+str(j) for i, j in edges)


def decode(s):
    edges = tuple((int(i), int(j)) for i, j in zip(s[::2], s[1::2]))
    require(len(s) == 16 and len(set(edges)) == 8 and set(edges) <= set(PAIRS),
            "invalid eight-grid graph")
    return edges


def nine():
    return sorted(code(edges) for edges, _ in census(9)
                  if not all(adj := neighbours(edges)) and not forbidden_pair(adj))


def eight_score(edges):
    adj = neighbours(edges)
    d = [len(t) for t in adj]
    mark = d.index(0) if 0 in d else None
    total = -8*SCALE*(28-sum(k*(k-1)//2 for k in d))
    for i in V:
        u = RATE[d[i]]
        labels = tuple(j for j in V if j != i and j not in adj[i] for _ in range(2))

        def weight(j, k):
            if j == k:
                return 2*u*(1-2*(j == mark))
            z = int(j == mark) + int(k == mark)
            x, y = (min(2, d[t]-int(k in adj[j])) for t in (j, k))
            return (max(2*SCALE+u*(1-z), SCALE*(x+y),
                        SCALE*(1+min(1, x)+min(1, y)))
                    - (SCALE+u//2)*z - (SCALE//2)*((d[j] == 1)+(d[k] == 1)))

        total += 2*max(sum(weight(j, k) for j, k in m) for m in matchings(labels))
        if mark is not None:
            total += 8*u//3
        total += {3: 4, 4: 24}.get(d[i], 0)
    return total


def eight():
    line, = (HERE / "eight.txt").read_text(encoding="ascii").splitlines()
    excluded = mask(decode(line))
    found = 0
    scores = Counter()
    count = labelled = 0
    for edges, orbit in census(8):
        count += 1
        labelled += len(orbit)
        if forbidden_pair(neighbours(edges)):
            continue
        value = eight_score(edges)
        if excluded in orbit:
            found += 1
            print("separate graph", line, "scaled score", value)
        else:
            scores[value] += 1
    require((count, labelled, found) == (77, 180390, 1), "eight-grid census")
    print("eight-grid orbits", count, "other tested", scores.total(),
          "largest scaled scores", sorted(scores.items(), reverse=True)[:6])
    require(max(scores) <= 69*SCALE, "eight-grid gap")
    # The separate graph requires an actual C++ square search.
    line, = (HERE / "eight-counts.txt").read_text(encoding="ascii").splitlines()
    name, *numbers = line.split()
    require(mask(decode(name)) == excluded and len(numbers) == 5 and numbers[-1] == "0",
            "bad saved transcript")


def main():
    graphs = nine()
    require(len(graphs) == 10, "nine-grid census")
    if sys.argv[1:] == ["--list"]:
        print(*graphs, sep="\n")
        return
    require(len(sys.argv) == 1, "expected no arguments or --list")
    rows = (HERE / "scores.txt").read_text(encoding="ascii").splitlines()
    require([s.split()[0] for s in rows] == graphs, "nine-grid graph list")
    for row in rows:
        name, grams, best = row.split()
        require(int(grams) > 0 and int(best) <= -7*SCALE, "nine-grid gap")
    for r in (2, 3):
        line_check(r)
    eight()
    require(90*(-7)+9*69 == -9, "final gap")
    print("Checked the two saved transcripts. Rerun the C++ searches for their proofs.")


if __name__ == "__main__":
    main()
