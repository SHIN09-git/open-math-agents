"""Rational, free-column reconstruction of all first moments. Python 3.10+."""

from collections import Counter
from functools import cache
from itertools import permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from layers import (GROUPS, PAIRS, description, moment_tables, null_rows,
                    representatives, totals)


def tag(edges):
    return description(edges).replace(" ", "")


@cache
def automorphisms(edges):
    # Only permute labels having the same degree in F.
    degrees = [sum(i in PAIRS[e] for e in edges) for i in range(7)]
    cells = [tuple(i for i in range(7) if degrees[i] == d) for d in sorted(set(degrees))]
    answer = []
    for parts in product(*(permutations(c) for c in cells)):
        p = dict(zip(sum(cells, ()), sum(parts, ())))
        image = tuple(PAIRS.index(tuple(sorted((p[i], p[j])))) for i, j in PAIRS)
        if tuple(sorted(image[j] for j in edges)) == edges:
            answer.append(image)
    return answer


def code(edges, matrix):
    return "".join(chr(ord("a") + matrix[i][j] + 8)
                   for i in edges for j in edges if j >= i)


def orbit(edges, matrix):
    return {"".join(chr(ord("a") + matrix[p[i]][p[j]] + 8)
                    for i in edges for j in edges if j >= i)
            for p in automorphisms(edges)}


def reconstruct(edges):
    """Obtain one full Gram matrix per compatible choice of the four free rows."""
    basis, rows = null_rows(edges)
    if len(basis) != 4:
        raise ValueError(("dimension", edges, basis))
    all_grams = {}

    def collect(groups, target):
        matrix = tuple(totals(next(iter(d.values()))[0]) for d in groups)
        if any(matrix[e][h] != matrix[h][e] for h in GROUPS for e in GROUPS):
            raise ValueError("asymmetric first moment")
        key = code(edges, matrix)
        if key in all_grams:
            raise ValueError("duplicate first moment")
        all_grams[key] = matrix
        return ()

    count = Counter()
    if list(moment_tables(edges, basis, rows, count, combine=collect)):
        raise ValueError("unexpected table")
    if len(all_grams) != count["first"]:
        raise ValueError("first moment count")
    answer = {}
    for key in sorted(all_grams):
        if key not in all_grams:
            continue
        images = orbit(edges, all_grams[key])
        if key != min(images) or not images <= all_grams.keys():
            raise ValueError("incomplete orbit")
        for z in images:
            del all_grams[z]
        answer[key] = len(images)
    return answer


def main():
    graphs = list(representatives(ten=True))
    if len(graphs) != 75:
        raise ValueError("census")
    total = kept = 0
    for edges in graphs:
        grams = reconstruct(edges)
        size = sum(grams.values())
        print("F", tag(edges), size, len(grams))
        for key, weight in grams.items():
            print("G", tag(edges), key, weight)
        total += size
        kept += len(grams)
        sys.stdout.flush()
    if total != 69509:
        raise ValueError("first moment total")
    print("Total", len(graphs), total, kept)


if __name__ == "__main__":
    main()
