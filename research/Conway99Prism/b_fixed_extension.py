"""Verify the fixed 44-row obstruction, the overlap bound, and the 45-row exchange."""
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
import re

from b_neighborhoods import COLOR, QUOTA, bits, verify_packing, verify_signed_row


HERE = Path(__file__).resolve().parent


def residual_graph(rows):
    used = Counter(p for row in rows for p in combinations(row, 2))
    assert all(used[p] <= quota for p, quota in QUOTA.items())
    neighbors = [set() for _ in COLOR]
    for (i, j), quota in QUOTA.items():
        if used[i, j] < quota:
            neighbors[i].add(j)
            neighbors[j].add(i)
    return used, neighbors


def clique_counts(neighbors):
    counts = Counter()

    def visit(size, remaining):
        counts[size] += 1
        for k, point in enumerate(remaining):
            visit(size + 1, [i for i in remaining[k + 1:] if i in neighbors[point]])

    visit(0, list(range(len(neighbors))))
    return [counts[k] for k in range(max(6, max(counts)) + 1)]


def check_fixed(rows):
    used, neighbors = residual_graph(rows)
    counts = clique_counts(neighbors)
    assert counts == [1, 36, 219, 311, 118, 11, 0]
    assert QUOTA[19, 33] == 2 and used[19, 33] == 1
    assert not (neighbors[19] & neighbors[33])
    print("original packing: residual cliques of sizes 0 through 6:", counts)
    print("pair (19, 33): required 2, already used 1; common residual neighbors: []")
    source = (HERE / "PrismBFixed44.lean").read_text(encoding="utf-8")
    for name, expected in (("rowMasks", [bits(row) for row in rows]),
                           ("residualMasks", [bits(ns) for ns in neighbors])):
        match = re.search(r"def " + name + r" : Array Nat := #(\[[\s\d,]+\])", source)
        assert match and json.loads(match[1]) == expected


def check_overlap(rows):
    weights = json.loads((HERE / "b-fixed44-weights.json").read_text(encoding="utf-8"))
    assert len(weights) == len(COLOR)
    assert all(len(row) == len(COLOR) and all(type(w) is int for w in row) for row in weights)
    old = set(rows)
    assert len(old) == 44
    pairs_by_color = [list(combinations((i for i, c in enumerate(COLOR) if c == color), 2))
                      for color in range(3)]
    assert list(map(len, pairs_by_color)) == [66, 66, 66]
    minima = [None, None]
    tally = [0, 0]
    for first, second, third in product(*pairs_by_color):
        row = tuple(sorted(first + second + third))
        known = int(row in old)
        score = sum(weights[i][j] for i, j in combinations(row, 2))
        assert score >= 500 * known
        tally[known] += 1
        minima[known] = score if minima[known] is None else min(minima[known], score)
    budget = sum(quota * weights[i][j] for (i, j), quota in QUOTA.items())
    assert tally == [287452, 44] and minima == [0, 500] and budget == 14419
    print("overlap: checked", sum(tally), "balanced six-sets; minimum scores (other, original):", minima)
    print("total score", budget, "; maximum possible original rows", budget // 500,
          "; minimum original rows to replace", len(old) - budget // 500)


def main():
    original = verify_packing(HERE / "b-six-packing.json")
    check_fixed(original)
    check_overlap(original)
    alternative = verify_packing(HERE / "b-six-packing-45.json")
    assert len(alternative) == 45
    excluded = verify_signed_row()
    assert not (set(original) | set(alternative)) & excluded
    removed = [k + 1 for k, row in enumerate(original) if row not in alternative]
    added = set(alternative) - set(original)
    assert removed == [5, 6, 11, 26, 43] and len(added) == 6
    _, neighbors = residual_graph(alternative)
    legal_sixes = clique_counts(neighbors)[6]
    assert legal_sixes == 0
    print("45-row exchange: removed original row numbers", removed, "(1-based), added", len(added),
          "rows; residual six-cliques:", legal_sixes)


if __name__ == "__main__":
    main()
