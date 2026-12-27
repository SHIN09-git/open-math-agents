"""Rebuild the prism tables from the original local enumeration. Python 3.10+."""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import prism_search as prism  # noqa: E402

F = 973_080
DEN = 243 * F**2
SIZES = {"A": (28_728, 846, 36, 749), "B": (28_416, 1_227, 24, 1_097)}
DIGESTS = {
    "A": "9b4cd57ffbe1bffd2c3f2509d522bbb3c1789fcefc43cab01c5cabb28724c20e",
    "B": "a8e11dbe62ed93cbcfc2f1e044adbf3d65b2a5acc87357e26ff7df1d029a97a9",
}


def require(test: bool, message: str) -> None:
    if not test:
        raise ValueError(message)


def determinant_pd(a: list[list[int]]) -> int:
    """Integer elimination. Positive leading pivots are checked, never assumed."""
    b = [row[:] for row in a]
    prev = 1
    for k in range(len(b)):
        pivot = b[k][k]
        require(pivot > 0, f"nonpositive principal minor at {k}")
        for i in range(k + 1, len(b)):
            for j in range(k + 1, len(b)):
                value, rem = divmod(b[i][j] * pivot - b[i][k] * b[k][j], prev)
                require(rem == 0, "inexact division in determinant")
                b[i][j] = value
        prev = pivot
    return prev


def check_prism() -> None:
    labels = prism.VERTICES
    shapes = prism.colorings()
    require(shapes == [prism.case_colors("A"), prism.case_colors("B"), (0, 1, 2) * 12],
            "unexpected colorings")
    p = prism.NBR
    h = [[27 * (i == j) - 9 * (j in p[i]) + 1 for j in labels] for i in labels]
    require(determinant_pd(h) == DEN * 9**35, "wrong determinant of H")
    for i, j in product(labels, repeat=2):
        entry = sum(h[i][k] * prism.U[k][j] for k in labels)
        require(entry == 9 * F * (i == j), "wrong inverse of H")
    require(all(sum(row) == F // 4 for row in prism.U), "wrong inverse row sum")
    require(prism.LIMIT == 10 * F // 3, "wrong diagonal constant")


def in_phase() -> tuple[int, int, int]:
    """Independent finite check of @willspag's desk note #77539."""
    colors = (0, 1, 2) * 12
    quota, _ = prism.local_data(colors)
    require(all(quota[i, i + 18] == 0 for i in range(18)), "a rung is available")
    weights = (0, 7, 4, 4, 0, -1, 0, -3, -4, -2)

    def distance(i: int, j: int) -> int:
        return min((i - j) % 18, (j - i) % 18)

    totals = [0] * 10
    for (i, j), count in quota.items():
        totals[distance(i, j)] += count
    require(totals == [0, 36, 108, 72, 144, 144, 72, 144, 144, 36], "position totals")
    target = sum(a * b for a, b in zip(totals, weights))
    scores = Counter(sum(weights[distance(i, j)] for i, j in combinations(row, 2))
                     for row in combinations(range(18), 6))
    require((sum(scores.values()), min(scores), target) == (18_564, -4, -252),
            "in-phase check failed")
    require(60 * min(scores) > target, "no separation")
    return sum(scores.values()), min(scores), target


def motions(colors: tuple[int, ...]) -> list[tuple[int, ...]]:
    result = []
    for swap, direction, offset in product(range(2), (1, -1), range(18)):
        g = tuple(18 * ((i // 18 + swap) % 2) + (offset + direction * (i % 18)) % 18
                  for i in range(36))
        if len({(colors[i], colors[g[i]]) for i in range(36)}) == 3:
            result.append(g)
    return result


def h(row: tuple[int, ...]) -> int:
    return sum(j in prism.NBR[i] for i, j in combinations(row, 2))


@dataclass
class Table:
    rows: list[tuple[int, ...]]
    q: list[int]
    representatives: list[int]
    centres: list[int]
    serialized: bytes


def build(case: str) -> Table:
    colors = prism.case_colors(case)
    quota, _ = prism.local_data(colors)
    group = motions(colors)
    labels = prism.VERTICES
    p = [[int(j in prism.NBR[i]) for j in labels] for i in labels]
    cap = [[10 if i == j else quota[min(i, j), max(i, j)] for j in labels] for i in labels]
    require(sum(quota[i, j] for i, j in quota if p[i][j]) == 36, "wrong total h")
    # Stable tie order is the product order in prism.local_rows, not lexicographic
    # order on the sorted six-tuples.
    entries = [(prism.LIMIT - prism.energy(r), r) for r in prism.local_rows(colors)]
    entries = sorted((e for e in entries if e[0] >= 0), key=lambda e: e[0])
    rows = [r for _, r in entries]
    q = [v for v, _ in entries]
    require(len(set(rows)) == len(rows) and min(q) > 0, "duplicated or null row")
    actions = [tuple(1 << x for x in g) for g in group]
    classes: dict[int, int] = {}
    reps, ids = [], []
    for i, row in enumerate(rows):
        key = min(sum(g[x] for x in row) for g in actions)
        if key not in classes:
            classes[key] = len(reps)
            reps.append(i)
        ids.append(classes[key])
        require(q[i] == q[reps[ids[-1]]], "motion changed the diagonal")
    centres = [j for j, i in enumerate(reps) if h(rows[i]) <= 1]
    sizes = (len(rows), len(reps), len(group), len(centres))
    require(sizes == SIZES[case], f"wrong sizes for {case}: {sizes}")
    lines = [sizes[:3], colors, *prism.U, *cap, *p, *group]
    lines.extend((q[i], ids[i], *r) for i, r in enumerate(rows))
    lines.append(reps)
    data = "".join(" ".join(map(str, line)) + "\n" for line in lines).encode("ascii")
    require(sha256(data).hexdigest() == DIGESTS[case], f"wrong table for {case}")
    return Table(rows, q, reps, centres, data)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(exist_ok=True, parents=True)
    check_prism()
    print("In phase (subsets, minimum, required total)", in_phase())
    for case in "AB":
        table = build(case)
        (args.output / f"{case}.txt").write_bytes(table.serialized)
        print(case, len(table.rows), "rows,", len(table.centres), "centres,", DIGESTS[case])


if __name__ == "__main__":
    main()
