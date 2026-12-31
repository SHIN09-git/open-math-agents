"""Check all remaining point classes and the coverage of the square search."""
from collections import Counter
from itertools import combinations_with_replacement
import sys

from charges import HERE, TARGET, UNIT, V, PAIRS, Point, require
from audit import BIT, census, forbidden_pair, mask, matchings, neighbours


def square_cases():
    lines = (HERE / "cases.txt").read_text(encoding="ascii").splitlines()
    require(lines and lines == sorted(set(lines)), "case list")
    excluded = {7: set(), 8: set()}
    for word in lines:
        require(len(word) in (14, 16), "case length")
        edges = tuple((int(x), int(y)) for x, y in zip(word[::2], word[1::2]))
        require(len(set(edges)) == len(edges) and set(edges) <= set(PAIRS), "edge list")
        excluded[len(edges)].add(mask(edges))
    if len(sys.argv) == 2:
        with open(sys.argv[1], encoding="ascii") as f:
            counts = sorted(row.split() for row in f)
        require([r[0] for r in counts] == lines, "wrong search coverage")
        for _, *numbers in counts:
            a, b, c, d, e = map(int, numbers)
            require(a >= b >= c >= d >= e == 0, "unresolved case or inconsistent transcript")
    else:
        require(len(sys.argv) == 1, "at most one path")
    return excluded


def bound(graph):
    point = Point(graph)
    total = -8*UNIT*point.cross
    for i in V:
        labels = tuple(j for j in V if j != i and j not in point.adj[i] for _ in range(2))
        price = point.price(i)
        # For each (number of loops, loops at the mark) keep the best
        # contribution to a single direction. Pair two directions freely.
        best = {}
        for pairs in matchings(labels):
            key = (sum(j == k for j, k in pairs), int((point.o, point.o) in pairs))
            score = sum(price(j,k) for j,k in pairs)
            best[key] = max(best.get(key, score), score)
        values = []
        for (b,z), (c,w) in combinations_with_replacement(best, 2):
            fee = point.cap(i, b+c, z+w)
            if fee is not None:
                values.append(best[b,z]+best[c,w]+fee)
        require(values, "no admissible flag")
        total += max(values)
    return total


def main():
    excluded = square_cases()
    seven = set()
    caps = {9: TARGET}
    for e in (5, 7, 8):
        count = Counter()
        active = set()
        for edges, orbit in census(e):
            count["labelled"] += len(orbit)
            count["orbits"] += 1
            if e in excluded and (found := excluded[e].intersection(orbit)):
                active.update(found)
                count["direct"] += 1
                if e == 7:
                    seven.update(orbit)
            elif e == 8 and any(mask(edges) ^ BIT[h] in seven for h in edges):
                count["subset"] += 1
            elif forbidden_pair(neighbours(edges)):
                count["degrees"] += 1
            else:
                count["scored"] += 1
                score = bound(edges)
                caps[e] = max(caps.get(e, score), score)
        if e in excluded:
            require(active == excluded[e] and len(active) == count["direct"], "duplicate orbit")
        print(e, *(count[k] for k in ("labelled", "orbits", "direct", "subset", "degrees", "scored")),
              caps[e])
    # One affine envelope also handles t=0,1.
    slope = 655335
    require(all(2*v <= -119400+slope*(9-e) for e,v in caps.items()), "point inequality")
    require(-119400*99+18*slope == -24570, "arithmetic")
    # For t=2 either one point has f=4, or 0..9 points have f=2.
    totals = [84*caps[9]+14*caps[8]+caps[5]]
    totals.extend((81+j)*caps[9]+(18-2*j)*caps[8]+j*caps[7] for j in range(10))
    print("t=2", *totals)
    require(max(totals) < 0, "global contradiction failed")


if __name__ == "__main__":
    main()
