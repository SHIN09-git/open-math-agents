"""Finite diagnostics for the quintic section argument. Run unoptimized."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import gcd, lcm, prod
from random import Random
import json

rng = Random(514337)
out = Counter()


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def minors(a, b):
    return tuple(a[i]*b[j] - a[j]*b[i] for i, j in combinations(range(len(a)), 2))


def project(R, P):
    return tuple(z + dot(R[3:], col) for z, col in zip(R[:3], zip(*P)))


def scale(v, b):
    t = b
    while t <= v:
        t *= b
    return t


def rand_mat():
    return [[rng.randrange(-23, 24) for _ in range(3)] for _ in range(2)]


def sample(b):
    xs = sorted(rng.randrange(2, 10**6) for _ in range(5))
    P = [scale(x, b) for x in xs]
    A = [b**(5-i)*prod(P[i+1:]) for i in range(5)]
    e = rng.randrange(1, 10**8)
    E = e*b**5*prod(P) + sum(a//b for a in A)
    code = e
    for x, W in zip(xs, P):
        code = b*(code*W+x)+1
    assert E + dot(A, xs) == code
    out["quintic_codes"] += 1

    m = rng.randrange(2, 10**7)
    while gcd(b, m) != 1:
        m += 1
    inv = pow(A[4], -1, m)
    B = [[int(i == j) for j in range(5)] for i in range(5)]
    B[4] = [(-a*inv) % m for a in A[:4]] + [m]
    for _ in range(10):
        i, j = rng.sample(range(5), 2)
        k = rng.randrange(-7, 8)
        for R in B:
            R[i] += k * R[j]
    linear = [dot(A, col) for col in zip(*B)]
    assert all(x % m == 0 for x in linear)
    assert all(gcd(*row) == 1 for row in B)
    rows = B + [linear]
    for _ in range(100):
        C, Q = rand_mat(), rand_mat()
        if not any(minors(*Q)):
            continue
        endpoints = [(project(R, C), project([0, 0, 0]+R[3:], Q)) for R in rows]
        if any(any(R[3:]) and not any(minors(*pair))
               for R, pair in zip(B, endpoints)):
            continue
        family = []
        for j in range(1, 206):
            cols = [tuple(x+j*y for x, y in zip(u, v)) for u, v in endpoints]
            if not all(any(minors(a, c)) for a, c in combinations(cols, 2)):
                break
            family.append(cols)
        if len(family) == 205:
            break
    else:
        raise AssertionError("no diagnostic pencil found")
    out["tested_pencils"] += 1
    out["valid_sections"] += 205
    # The pairwise gcd divides every nonzero 5x5 minor. The displayed
    # one below is det((k-j) Q[:,i,j]) up to sign.
    qdet = next(abs(x) for x in minors(*Q) if x)
    for i, R in enumerate(B):
        values = [gcd(*cols[i]) for cols in family]
        if not any(R[3:]):
            assert max(values) == 1
        else:
            for minor in minors(*endpoints[i]):
                assert minor % lcm(*values) == 0
        nonunits = [(j, val) for j, val in enumerate(values) if val > 1]
        pair_product = 1
        for (j, s), (k, t) in combinations(nonunits, 2):
            g = gcd(s, t)
            assert qdet * (k-j)**2 % g == 0
            pair_product *= g
        assert (lcm(*values) * pair_product) % prod(values) == 0
        out["row_gcd_checks"] += 1


for base in range(2, 12):
    for _ in range(3):
        sample(base)

for _ in range(10000):
    a, b, c, d, e, f, x, y = (rng.randrange(-50, 51) for _ in range(8))
    delta = b*b - 4*a*c
    g, j = b*d-2*a*e, d*d-4*a*f
    U, W, T = delta*y+g, 2*a*x+b*y+d, g*g-delta*j
    equation = a*x*x+b*x*y+c*y*y+d*x+e*y+f
    assert U*U-delta*W*W-T == -4*a*delta*equation
    out["norm_identities"] += 1

for delta in (-23, -17, -7, -1, 2, 3, 5, 6, 7, 17, 21, 30):
    reps = {}
    for u in range(-70, 71):
        for v in range(-40, 41):
            if gcd(u, v) != 1:
                continue
            n = u*u-delta*v*v
            key = (n, u*pow(v, -1, abs(n)) % abs(n))
            if key in reps:
                a, b = reps[key]
                r, s = u*a - delta*v*b, v*a - u*b
                assert r % n == s % n == 0
                assert (r//n)**2-delta*(s//n)**2 == 1
                out["unit_quotients"] += 1
            else:
                reps[key] = (u, v)

for t in range(8, 11):
    for ls in combinations_with_replacement(range(1, 10), t):
        S, s = sum(ls), sum(ls[:t-5])
        h = S - 2*s
        assert t*h >= (10-t)*S
        if 40*h < S:
            assert t == 10 and 40*ls[0] > 3*S and 2*s >= 39*h
        elif 50*ls[-5] <= 23*h:
            assert 500*(h-2*ls[-5]) >= S
        else:
            assert 10*s > 13*h
        out[f"t{t}_widths"] += 1

alpha = F(448, 1000)
assert alpha**2 * 5 > 1
q = F(32, 1000)
assert alpha * (F(1,5) - F(99,1000)*F(13,10)) < q
assert max(F(7,3)+alpha, 2+2*alpha) < 3
assert max(F(7,15)+q, F(2,5)+2*q) < F(499,1000)
assert F(3,500)*F(2,25) == F(3,6250) < F(1,1000)
assert F(3,6250)/9 > F(1,20000)
assert F(7,15) + F(1,150) <= F(1,2) - F(1,50)
print(json.dumps(out, indent=2, sort_keys=True))
