"""Check four small witnesses. Pass the covers file to classify all 192 candidates."""

from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import sys

from finish import ensure, join, main as finish, quota_ok


def bits(mask):
    while mask:
        yield (mask & -mask).bit_length() - 1
        mask &= mask - 1


def build(record):
    """X 0..11, T endpoints 12..17, p 18, S endpoints 19..26, Z 27..50."""
    lines = record.splitlines()
    ensure(len(lines) == 13, "record length")
    adj = [0] * 51
    for e in (12, 14, 16, 19, 21, 23, 25):
        join(adj, 18, e)
        join(adj, 18, e + 1)
        join(adj, e, e + 1)

    def square(start, u, v):
        for k in range(4):
            join(adj, start + k, u + k // 2)
            join(adj, start + k, v + k % 2)
            for d in (1, 2):
                if not k & d:
                    join(adj, start + k, start + k + d)

    for i in range(3):
        square(4 * i, 12 + 2 * i, 12 + 2 * ((i + 1) % 3))
    for i, (u, v) in enumerate(combinations(range(4), 2)):
        square(27 + 4 * i, 19 + 2 * u, 19 + 2 * v)
        blocks = lines[i + 1].split()
        ensure(len(blocks) == 4 and all(len(b) == 3 for b in blocks), "square")
        for j, block in enumerate(blocks):
            for x in block:
                ensure(0 <= int(x, 16) < 12, "corner index")
                join(adj, int(x, 16), 27 + 4 * i + j)
    mates = lines[7].split()
    ensure(len(mates) == 3, "matching count")
    for i, m in enumerate(mates):
        ensure(sorted(m) == list("0123"), "permutation")
        for j, k in enumerate(m):
            join(adj, 27 + 4 * i + j, 27 + 4 * (5 - i) + int(k))

    w = [int(t) for s in lines[8:] for t in s.split()]
    ensure(len(w) == 51 and max(map(abs, w)) <= 2, "witness range")
    ensure(quota_ok(adj) and sum(x.bit_count() for x in adj) == 426, "candidate")
    squares = sum(x * x for x in w)
    edges = sum(w[i] * w[j] for i in range(51) for j in bits(adj[i]) if j < i)
    q = 4 * squares + 2 * edges
    ensure(q == -2, "negative form")
    print(f"{lines[0]}: sum of squares {squares}, edge sum {edges}, form {q}")
    return adj


def trace10(adj):
    """Number of closed walks of length ten with a distinguished starting point."""
    rows = [tuple(bits(mask)) for mask in adj]
    total = 0
    for i in range(51):
        v = [0] * 51
        v[i] = 1
        for _ in range(5):
            v = [sum(v[j] for j in row) for row in rows]
        total += sum(x * x for x in v)  # trace(A^10) = sum of squares of A^5.
    return total


def mapped(row, image):
    return sum(1 << image[i] for i in bits(row))


def partial_maps(source, target, old, new, group, dest):
    """Endpoint images determine the corresponding corner images."""
    lookup = {tuple(sorted(set(bits(target[z])) & set(new))): z for z in dest}
    ensure(len(lookup) == len(dest), "corner labels")
    ends = [tuple(set(bits(source[x])) & set(old)) for x in group]
    n = len(old) // 2
    for order in permutations(range(n)):
        for flips in product((0, 1), repeat=n):
            image = {e: new[2 * order[i // 2] + (flips[i // 2] ^ (i % 2))]
                     for i, e in enumerate(old)}
            for x, pair in zip(group, ends):
                image[x] = lookup[tuple(sorted(image[e] for e in pair))]
            yield image


def isomorphic(source, target):
    # finish.py numbers Z before the eight S endpoints.
    ts = list(partial_maps(source, target, range(12, 18), range(12, 18),
                           range(12), range(12)))
    for s in partial_maps(source, target, range(43, 51), range(19, 27),
                          range(19, 43), range(27, 51)):
        # First test the edges within Z, then check the entire adjacency matrix.
        if not all(mapped(source[x] & (((1 << 24) - 1) << 19), s) == target[s[x]] >> 27 << 27
                   for x in range(19, 43)):
            continue
        for t in ts:
            image = {18: 18} | t | s
            if all(mapped(source[i], image) == target[image[i]] for i in range(51)):
                ensure(sorted(image.values()) == list(range(51)), "bijection")
                return True
    return False


def verify(filename=None):
    text = Path(__file__).with_name("witnesses.txt").read_text(encoding="ascii")
    models = [build(record) for record in text.strip().split("\n\n")]
    traces = [trace10(a) for a in models]
    ensure(len(models) == len(set(traces)) == 4, "four distinct models")
    print("Traces of tenth powers:", *traces)
    if filename is None:
        return
    counts = Counter()

    def classify(graph):
        key = trace10(graph)
        ensure(key in traces, "unknown trace")
        index = traces.index(key)
        ensure(isomorphic(graph, models[index]), "missing isomorphism")
        counts[index + 1] += 1

    with open(filename, encoding="ascii") as data:
        finish(data, classify)
    ensure(counts == {1: 48, 2: 48, 3: 48, 4: 48}, "class sizes")
    print("Verified isomorphisms by class:", dict(sorted(counts.items())))


if __name__ == "__main__":
    if len(sys.argv) > 2:
        raise SystemExit("usage: python -B witnesses.py [covers.txt]")
    verify(*sys.argv[1:])
