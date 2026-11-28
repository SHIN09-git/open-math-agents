"""Replay the B exclusions, fresh partial packings, and upper bounds using integer arithmetic."""
from itertools import combinations, product
import argparse
import json
from pathlib import Path

from b_fixed_extension import clique_counts, residual_graph
from b_neighborhoods import COLOR, QUOTA, pair_options, verify_packing
from prism_search import LIMIT, NBR, U, energy, local_rows


HERE = Path(__file__).resolve().parent
SEED = (0, 8, 9, 11, 21, 31)
PAIR_ORDER = "lexicographic on 0 <= i < j < 36"


def images(row):
    for swap in range(2):
        for reflect in range(2):
            for turn in range(6):
                yield tuple(sorted(18 * ((i // 18 + swap) % 2)
                                   + ((1 - i if reflect else i) + 3 * turn) % 18 for i in row))


def check_symmetries():
    permutations = list(zip(*(images((i,)) for i in range(36))))
    for perm in permutations:
        g = [p[0] for p in perm]
        assert len(set(g)) == 36
        for (i, j), q in QUOTA.items():
            assert (COLOR[i] == COLOR[j]) == (COLOR[g[i]] == COLOR[g[j]])
            assert (j in NBR[i]) == (g[j] in NBR[g[i]])
            assert q == QUOTA[tuple(sorted((g[i], g[j])))]
            assert U[i][j] == U[g[i]][g[j]]


def verify(path):
    check_symmetries()
    data = json.loads(path.read_text(encoding="utf-8"))
    assert data["pair_order"] == PAIR_ORDER
    pairs = list(combinations(range(36), 2))
    pi = {p: i for i, p in enumerate(pairs)}
    candidates = [(r, frozenset(combinations(r, 2))) for r in local_rows(COLOR) if energy(r) <= LIMIT]
    domain = {r for r, _ in candidates}
    excluded = set()
    for cert in data["certificates"]:
        row = tuple(cert["row"])
        assert row in domain
        weights = cert["weights"]
        assert len(weights) == len(pairs) and all(type(v) is int for v in weights)
        row_pairs = frozenset(combinations(row, 2))
        exhausted = {pair for pair in row_pairs if QUOTA[pair] == 1}
        total = sum(weights[pi[p]] * q for p, q in QUOTA.items()) - sum(weights[pi[p]] for p in row_pairs)
        minimum = None
        count = 0
        for partner, partner_pairs in candidates:
            if partner == row or not exhausted.isdisjoint(partner_pairs) or not pair_options(row, partner):
                continue
            value = sum(weights[pi[p]] for p in partner_pairs)
            minimum = value if minimum is None else min(value, minimum)
            count += 1
        assert (minimum, total, count) == (cert["lowest_companion_score"], cert["remaining_score"],
                                          cert["companion_count"])
        assert 59 * minimum > total
        orbit = set(images(row))
        assert orbit <= domain and not excluded.intersection(orbit)
        excluded |= orbit
    previous = set(images(SEED))
    print(len(data["certificates"]), "seeds verified,", len(excluded), "labeled excluded rows")
    print("Previously excluded:", len(previous), "in both:", len(excluded & previous),
          "total excluded:", len(excluded | previous), "remaining:", len(domain - excluded - previous))
    return excluded | previous


def read_packing(path):
    return {tuple(r) for r in json.loads(path.read_text(encoding="utf-8"))}


def verify_overlap(path):
    """Return each named packing and its independently checked full-solution overlap cap."""
    data = json.loads(path.read_text(encoding="utf-8"))
    assert data["pair_order"] == PAIR_ORDER
    pairs = list(combinations(range(36), 2))
    index = {p: k for k, p in enumerate(pairs)}
    color_pairs = [list(combinations((i for i, c in enumerate(COLOR) if c == v), 2)) for v in range(3)]
    assert list(map(len, color_pairs)) == [66, 66, 66]
    results = []
    checks = []
    for cert in data["certificates"]:
        source = path.parent / cert["packing"]
        pack = read_packing(source)
        assert all(len(r) == 6 and tuple(sorted(set(r))) == r and all(0 <= i < 36 for i in r)
                   and all(sum(COLOR[i] == c for i in r) == 2 for c in range(3)) for r in pack)
        weights, scale, offset = cert["weights"], cert["scale"], cert["offset"]
        assert len(weights) == len(pairs) and all(type(w) is int for w in weights)
        assert type(scale) is int and scale > 0 and type(offset) is int
        checks.append((pack, weights, scale, offset))
        total = 60 * offset + sum(QUOTA[p] * weights[i] for i, p in enumerate(pairs))
        bound = total // scale
        assert (total, bound) == (cert["total"], cert["bound"])
        results.append((source, bound))
    for a, b, c in product(*color_pairs):
        row = tuple(sorted(a + b + c))
        coords = [index[p] for p in combinations(row, 2)]
        for pack, weights, scale, offset in checks:
            assert offset + sum(weights[i] for i in coords) >= scale * (row in pack)
    for cert in data["certificates"]:
        print(cert["packing"], "overlap checked on 287496 balanced rows:",
              cert["total"], "//", cert["scale"], "=", cert["bound"])
    return results


def verify_fresh(path, excluded):
    rows = verify_packing(path)
    selection = set(rows)
    assert selection.isdisjoint(excluded)
    old = read_packing(HERE / "b-six-packing.json")
    overlap = len(old.intersection(rows))
    image_overlaps = [len(old.intersection(group)) for group in zip(*(images(r) for r in rows))]
    assert max(image_overlaps) <= 28
    _, graph = residual_graph(rows)
    print(path.name, "old overlap:", overlap, "largest overlap across its 24 images:", max(image_overlaps))
    print("residual clique counts starting at size 0:", clique_counts(graph))
    glide = {tuple(sorted(18 * (1 - i // 18) + (i + 3) % 18 for i in r)) for r in rows}
    print("invariant under shifting three columns and swapping rings:", glide == selection)
    return selection


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path, nargs="?", default=HERE / "b-fresh-exclusions.json")
    parser.add_argument("--overlap", type=Path, default=HERE / "b-fresh-overlap.json")
    parser.add_argument("--packing", type=Path, action="append",
                        help="check a particular packing; defaults to the two in the overlap certificate")
    args = parser.parse_args()
    excluded = verify(args.file)
    bounds = verify_overlap(args.overlap)
    paths = args.packing or [path for path, _ in bounds]
    selections = [verify_fresh(path, excluded) for path in paths]
    for (i, a), (j, b) in combinations(enumerate(selections), 2):
        print("rows common to", paths[i].name, "and", paths[j].name, ":", len(a & b))
