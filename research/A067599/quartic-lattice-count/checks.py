"""Sanity checks on the quartic-lattice argument, not verification
of either determinant-method input or of the asymptotic proof.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations, product
from math import gcd, prod
from random import Random
import json

rng = Random(7273991)
counts = Counter()


def scales(x, b):
    p = b
    while p <= x:
        p *= b
    return p


def coeff(b, P):
    return tuple(b ** (4 - i) * prod(P[i+1:]) for i in range(4))


def dot(a, x):
    return sum(u * v for u, v in zip(a, x))


def det(rows):
    out = 0
    for p in permutations(range(4)):
        inv = sum(x > y for i, x in enumerate(p) for y in p[i+1:])
        out += (-1)**inv * prod(row[i] for row, i in zip(rows, p))
    return out


def lattice(A, m):
    # An explicit basis of {v : m | A.v}; then scramble columns
    # by integral unimodular operations. Reduction is not needed
    # for testing determinant and primitivity.
    B = [[int(i == j) for j in range(4)] for i in range(4)]
    inv = pow(A[3], -1, m)
    B[3] = [(-a * inv) % m for a in A[:3]] + [m]
    for _ in range(8):
        i, j = rng.sample(range(4), 2)
        k = rng.randrange(-3, 4)
        for row in B:
            row[i] += k * row[j]
    assert all(dot(A, col) % m == 0 for col in zip(*B))
    assert det(B) == m
    assert all(gcd(*row) == 1 for row in B)
    return B


def top(B):
    # Monomials are labelled by sorted tuples of variable indices.
    f = {(): 1}
    for row in B:
        g = defaultdict(int)
        for key, val in f.items():
            for i, r in enumerate(row):
                g[tuple(sorted(key + (i,)))] += r * val
        f = g
    assert gcd(*f.values()) == 1
    return f


for b in range(2, 17):
    for _ in range(120):
        xyz = sorted(rng.randrange(2, 10**9) for _ in range(4))
        P = [scales(x, b) for x in xyz]
        A = coeff(b, P)
        e = rng.randrange(1, 10**9)
        E = e * b**4 * prod(P) + sum(a // b for a in A)
        code = e
        for x, p in zip(xyz, P):
            code = b * (code * p + x) + 1
        assert E + dot(A, xyz) == code and E % b == 1
        counts["quartic_codes"] += 1
        m = rng.randrange(2, 10**8)
        while gcd(b, m) != 1:
            m += 1
        B = lattice(A, m)
        f = top(B)
        t = [rng.randrange(-7, 8) for _ in range(4)]
        assert sum(v * prod(t[i] for i in key) for key, v in f.items()) == prod(
            dot(row, t) for row in B)
        counts["primitive_quartics"] += 1

for b in range(2, 6):
    for ls in combinations_with_replacement((1, 2), 4):
        P = [b**i for i in ls]
        A = coeff(b, P)
        seen = set()
        for v in product(*(range(-(p // 4), p // 4 + 1) for p in P)):
            val = dot(A, v)
            assert val not in seen
            seen.add(val)
            if val == 0:
                assert not any(v)
            counts["short_vectors"] += 1

for t in range(6, 9):
    for ls in combinations_with_replacement(range(1, 12), t):
        S = sum(ls)
        s = sum(ls[:t-4])
        h = S - 2*s
        assert t*h >= (8-t)*S >= 0
        if 16*ls[-4] > 7*h:
            assert 4*s > 3*h
        if t == 8:
            assert h >= ls[-1] - ls[0]
        if 16*h < S:
            assert t == 8 and 16*ls[0] > S
        counts[f"t{t}_widths"] += 1

# Check both terms of the auxiliary bound and all rational margins
# with exact powers; no floating-point estimates are used.
a = F(63, 100)
bnd = F(247, 500)
assert 4 * a**3 > 1
nu = F(1182, 10000)
assert a * (F(1, 4) - F(3, 4) / 12) < nu
assert max(F(3, 2) + a, 1 + 2*a) <= F(226, 100) < 4
small = F(4, 9) + F(7, 16) / 9
large = 2 - 4*F(7, 16)
medium = max(F(3, 8) + nu, F(1, 4) + 2*nu)
assert small == F(71, 144)
assert max(small, large, medium) < bnd
saving = F(1, 2) - bnd
assert saving / 7 > F(1, 1200)
assert 1500*saving == 9
print(json.dumps(dict(counts=counts, width_exponent=str(bnd),
                      before_log_losses=list(map(str, [small, large, medium])),
                      saving_per_defect=str(saving)), indent=2, sort_keys=True))
