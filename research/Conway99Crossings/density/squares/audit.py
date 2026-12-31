"""Census of seven-line graphs, bridge weights and verification of the run.

Only the standard library is needed. The counts file is a compact transcript.
To verify the search itself, run search.cpp and supply its actual output.
"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parent
V = range(7)
PAIRS = tuple(combinations(V, 2))
BIT = {e: 1 << j for j, e in enumerate(PAIRS)}
ACTIONS = tuple(tuple(BIT[tuple(sorted((p[a], p[b])))] for a, b in PAIRS)
                for p in permutations(V))


def require(condition, msg):
    if not condition:
        raise ValueError(msg)


def parse(code):
    require(len(code) == 18 and set(code) <= set("0123456"), "bad pattern")
    edges = tuple((int(a), int(b)) for a, b in zip(code[::2], code[1::2]))
    require(len(set(edges)) == 9 and set(edges) <= set(PAIRS), "bad pair")
    return edges


def mask(edges):
    return sum(BIT[e] for e in edges)


def neighbours(edges):
    sets = [set() for _ in V]
    for i, j in edges:
        sets[i].add(j)
        sets[j].add(i)
    return sets


def census(r):
    """All labelled graphs are visited. Remove one entire orbit at a time."""
    seen = set()
    for idx in combinations(range(21), r):
        m = sum(1 << j for j in idx)
        if m in seen:
            continue
        orbit = {sum(action[j] for j in idx) for action in ACTIONS}
        require(seen.isdisjoint(orbit), "overlapping orbits")
        seen.update(orbit)
        edges = tuple(PAIRS[j] for j in idx)
        adj = neighbours(edges)
        if max(map(len, adj)) > 4:
            continue
        if any(all(b in adj[a] for a, b in combinations(q, 2))
               for q in combinations(V, 4)):
            continue
        yield edges, orbit
    require(len(seen) == comb(21, r), "incomplete labelled census")


def forbidden_pair(adj):
    # Section 3 of double_hits. Two nonadjacent degree-four vertices
    # cannot have a common non-neighbour distinct from both of them.
    return any(len(adj[i]) == len(adj[j]) == 4 and j not in adj[i]
               and len(adj[i] | adj[j]) < 5 for i, j in PAIRS)


@lru_cache(None)
def matchings(labels):
    """Pair equal copies indistinguishably. Each pair is stored in order."""
    if not labels:
        return frozenset({()})
    return frozenset(
        tuple(sorted(((labels[0], labels[j]),) + rest))
        for j in range(1, len(labels))
        for rest in matchings(labels[1:j] + labels[j+1:])
    )


def bridge(edges):
    adj = neighbours(edges)
    d = list(map(len, adj))
    require(d.count(0) == 1, "expected one unused line")
    o = d.index(0)

    def weight(i, j):
        if i == j:
            return 0
        common = int(j in adj[i])
        a, b = (min(2, d[x] - common) for x in (i, j))
        return max(2, a+b) - int(i == o) - int(j == o)

    optimum = []
    for k in V:
        labels = tuple(i for i in V if i != k and i not in adj[k] for _ in range(2))
        options = matchings(labels)
        costs = {m: sum(weight(i, j) for i, j in m) for m in options}
        best = max(costs.values())
        optimum.append((best, [m for m in options if costs[m] == best]))
    disjoint = sum(not set(e).intersection(f) for e, f in combinations(edges, 2))
    require(disjoint == 36 - sum(comb(x, 2) for x in d), "edge pairs")
    scores = tuple(t for t, _ in optimum)
    gap = 4*disjoint - sum(scores)
    require(gap >= 0, "excess bridge score")
    if gap == 0:
        for k, (_, options) in enumerate(optimum):
            for m in options:
                require(all(i != j or i == o for i, j in m), "active loop")
                if d[k] == 3:
                    require((o, o) in m, "split zero at a degree-three base")
        if 3 not in d:
            high = {i for i in V if d[i] == 4}
            low = {i for i in V if d[i] == 2}
            require(len(low) == len(high) == 3, "degree sequence")
            require(all(high - {i} <= adj[i] for i in high), "high triangle")
            require(all(adj[i] <= high for i in low), "low adjacency")
            require(len({tuple(sorted(adj[i])) for i in low}) == 3, "low types")
            for k in low:
                h, = high - adj[k]
                j, l = sorted(low - {k})
                pair = lambda a, b: tuple(sorted((a, b)))
                forms = [((o, o), pair(h, j), pair(h, l), (j, l)),
                         (pair(h, o), pair(h, o), (j, l), (j, l))]
                require(set(optimum[k][1]) == {tuple(sorted(x)) for x in forms},
                        "unexpected low-base optimum")
    return ("".join(str(a)+str(b) for a, b in edges),
            "".join(map(str, d)), disjoint, scores, gap)


def check_patterns(codes):
    wanted = {mask(parse(code)) for code in codes}
    require(len(wanted) == len(codes), "repeated edge set")
    counts, labelled = Counter(), Counter()
    table = []
    for edges, orbit in census(9):
        adj = neighbours(edges)
        if all(adj):
            group = "nine-covered"
            hits = wanted.intersection(orbit)
            require(len(hits) == 1, f"missing or redundant orbit at {edges}")
            wanted.difference_update(hits)
        elif forbidden_pair(adj):
            group = "four-four"
        else:
            group = "nine-uncovered"
            table.append(bridge(edges))
        counts[group] += 1
        labelled[group] += len(orbit)
    require(not wanted, "extra patterns")
    require(counts == {"nine-covered": 76, "four-four": 1, "nine-uncovered": 10},
            "wrong census")
    require(labelled == {"nine-covered": 202545, "four-four": 630,
                         "nine-uncovered": 20230}, "wrong labelled census")
    for key in counts:
        print(key, counts[key], "orbits,", labelled[key], "labelled graphs")
    print("edges degrees crossings scores gap")
    for code, d, m, scores, gap in sorted(table):
        print(code, d, m, *scores, gap)
    require(Counter(row[-1] for row in table) == {0: 6, 2: 2, 4: 2}, "gaps")


def records(path):
    result = {}
    for line in path.read_text(encoding="ascii").splitlines():
        code, *fields = line.split()
        require(code not in result and len(fields) == 5, "bad or duplicate row")
        row = tuple(map(int, fields))
        require(all(a >= b for a, b in zip(row, row[1:])) and row[-1] == 0,
                f"invalid counts or OPEN pattern {code}")
        result[code] = row
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("output", nargs="?", type=Path)
    p.add_argument("--census-only", action="store_true")
    args = p.parse_args()
    codes = (ROOT / "cases.txt").read_text(encoding="ascii").split()
    check_patterns(codes)
    if args.census_only:
        return
    reference = records(ROOT / "counts.txt")
    require(set(reference) == set(codes), "incomplete transcript")
    if args.output:
        require(records(args.output) == reference, "counts differ from reference")
        print("Recomputed counts agree.")
    else:
        print("Checked the saved transcript. The C++ search was not rerun.")
    print("Totals:", *map(sum, zip(*reference.values())))


if __name__ == "__main__":
    main()
