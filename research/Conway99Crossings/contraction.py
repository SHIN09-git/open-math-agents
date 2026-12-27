"""Supplementary check of the doubled-hexagon lemma. Python 3.10+, standard library."""

from collections import Counter
from itertools import product


def require(ok, message):
    if not ok:
        raise ValueError(message)


def matchings(unused, forbidden=frozenset()):
    if not unused:
        yield ()
        return
    x = min(unused)
    for y in sorted(unused - {x}):
        edge = x, y
        if (x // 2 - y // 2) % 6 in (1, 5) and edge not in forbidden:
            for rest in matchings(unused - {x, y}, forbidden):
                yield (edge,) + rest


def contraction(base, left, right):
    group = {v: i for i, pair in enumerate(base) for v in pair}
    return Counter(tuple(sorted((group[x], group[y]))) for x, y in left + right)


def doubled(edges):
    if len(edges) != 6 or set(edges.values()) != {2}:
        return False
    adj = [set() for _ in range(6)]
    for a, b in edges:
        adj[a].add(b)
        adj[b].add(a)
    reached = {0}
    for _ in range(5):
        reached = reached.union(*(adj[v] for v in reached))
    return all(len(row) == 2 for row in adj) and len(reached) == 6


def main():
    points = frozenset(range(12))
    base = tuple((2 * i, 2 * i + 1) for i in range(6))
    tested = 0
    for left in matchings(points):
        for right in matchings(points, frozenset(left)):
            if not doubled(contraction(base, left, right)):
                continue
            tested += 1
            require(not doubled(contraction(left, right, base)), "second contraction")
            require(not doubled(contraction(right, base, left)), "third contraction")
    require(tested == 1280, "candidate count")
    print(f"{tested} ordered pairs, no second doubled hexagon")

    # The unknowns are negatives of common-label inner products, at most
    # four by the scaled norm. The proof in contraction.md uses no search.
    possible = [(a, b, c) for a, b, c in product(range(5), repeat=3)
                if a + b + c == 4 and b + c <= 2 and a + c <= 2]
    require(possible == [(2, 2, 0)], "Gram entries")
    print(f"Scaled Gram parameters {possible[0]}")


if __name__ == "__main__":
    main()
