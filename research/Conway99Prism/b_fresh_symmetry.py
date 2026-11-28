"""Exhaust all sets of 60 neighborhoods fixed by either of two order-six prism symmetries."""
from collections import Counter, defaultdict
from itertools import combinations
from time import monotonic
import argparse

from b_fresh_verify import check_symmetries
from b_neighborhoods import COLOR, QUOTA, pair_options
from prism_search import LIMIT, energy, local_rows


def powers(row, swap):
    return [tuple(sorted(18 * ((i // 18 + swap * t) % 2) + (i + 3 * t) % 18 for i in row))
            for t in range(6)]


def indices(mask):
    while mask:
        bit = mask & -mask
        mask -= bit
        yield bit.bit_length() - 1


def search(swap):
    # The generator shifts both rings by three columns and optionally swaps them.
    check_symmetries()
    assert all(QUOTA[t] == q for p, q in QUOTA.items() for t in powers(p, swap))
    rows = {r for r in local_rows(COLOR) if energy(r) <= LIMIT}
    pairs = sorted({min(powers(p, swap)) for p, q in QUOTA.items() if q})
    pair_index = {p: k for k, p in enumerate(pairs)}
    singles = sum(1 << k for k, p in enumerate(pairs) if QUOTA[p] == 1)
    all_pairs = (1 << len(pairs)) - 1
    seen_triples = {}
    one, two, blocks, triples = [], [], [], []
    for seed in sorted(rows):
        orbit = sorted(set(powers(seed, swap)))
        if seed != orbit[0]:
            continue
        assert set(orbit) <= rows
        counts = Counter(p for row in orbit for p in combinations(row, 2))
        if any(c > QUOTA[p] for p, c in counts.items()):
            continue
        # The generator preserves the pair test, so one endpoint may be fixed at the seed.
        if any(not pair_options(seed, other) for other in orbit[1:]):
            continue
        a = b = 0
        for p, c in counts.items():
            if p in pair_index:
                bit = 1 << pair_index[p]
                a |= bit
                if c == 2:
                    b |= bit
        # A triple of prism vertices cannot occur in two neighborhoods.
        tr = set()
        for t in combinations(seed, 3):
            if t not in seen_triples:
                orbit_t = powers(t, swap)
                seen_triples.update(dict.fromkeys(orbit_t, min(orbit_t)))
            tr.add(seen_triples[t])
        one.append(a)
        two.append(b)
        blocks.append(orbit)
        triples.append(tr)
    m = len(blocks)
    by_pair = [0] * len(pairs)
    twice = [0] * len(pairs)
    by_triple = defaultdict(int)
    for k in range(m):
        bit = 1 << k
        for j in indices(one[k]):
            by_pair[j] |= bit
        for j in indices(two[k]):
            twice[j] |= bit
        for t in triples[k]:
            by_triple[t] |= bit
    universe = (1 << m) - 1
    allowed = []
    for k in range(m):
        forbidden = 1 << k
        for j in indices(one[k]):
            forbidden |= by_pair[j] if (singles | two[k]) >> j & 1 else twice[j]
        for t in triples[k]:
            forbidden |= by_triple[t]
        allowed.append(universe ^ forbidden)
    case = "shift by 3 and swap rings" if swap else "shift by 3"
    print(case, "possible row orbits:", m, "positive-quota pair orbits:", len(pairs), flush=True)
    nodes = 0

    def visit(available, touched, full):
        nonlocal nodes
        nodes += 1
        if full == all_pairs:
            return True
        best = m + 1
        domain = 0
        # Some selected orbit must cover each unfilled pair. Branch on the rarest.
        for j in indices(all_pairs ^ full):
            pool = by_pair[j] & available
            n = pool.bit_count()
            if not n:
                return False
            if not ((singles | touched) >> j & 1) and n == 1 and not (pool & twice[j]):
                return False
            if n < best:
                domain, best = pool, n
        for k in indices(domain):
            # This branch takes k as the first selected orbit among the remaining choices.
            available ^= 1 << k
            newly = one[k] & touched
            left = available & allowed[k]
            for j in indices(newly):
                left &= ~by_pair[j]
            if visit(left, touched | one[k], full | newly | two[k] | (one[k] & singles)):
                return True
        return False
    possible = visit(universe, 0, 0)
    print("relaxed cover exists:", possible, "recursive calls:", nodes, flush=True)
    assert not possible


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument("--case", choices=("rotation", "glide", "both"), default="both")
    case = parser.parse_args().case
    start = monotonic()
    for swap in (False, True):
        if case == "both" or case == ("glide" if swap else "rotation"):
            search(swap)
    print("seconds:", round(monotonic()-start, 2))
