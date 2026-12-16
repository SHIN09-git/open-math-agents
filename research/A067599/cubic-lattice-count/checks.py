"""Finite arithmetic diagnostics, not a proof of any asymptotic."""
from collections import Counter
from itertools import combinations_with_replacement, permutations, product
from math import gcd, prod
import json
from random import Random

counts = Counter()
rng = Random(610381)


def digit_scale(x, b):
    v = b
    while v <= x:
        v *= b
    return v


def coeffs(b, P, Q, R):
    return (b**3 * Q * R, b**2 * R, b), b**2 * Q * R + b * R + 1


def check_expansion(b, e, xyz):
    P, Q, R = scales = tuple(digit_scale(v, b) for v in xyz)
    F, offset = coeffs(b, *scales)
    code = e
    for value, radix in zip(xyz, scales):
        code = b * (code * radix + value) + 1
    E = e * b**3 * P * Q * R + offset
    Y = digit_scale(e, b) * b**3 * P * Q * R
    assert Y <= b * E < b * code < b * Y
    assert E + sum(a * x for a, x in zip(F, xyz)) == code
    counts["digit_expansions"] += 1


def check_planted(b, m, xyz):
    # Set the constant to force one point. No primality/fixed-point claim.
    scales = tuple(digit_scale(v, b) for v in xyz)
    F, _ = coeffs(b, *scales)
    n = m * prod(xyz)
    Y = digit_scale(n, b)
    E = n - sum(a * x for a, x in zip(F, xyz))
    assert E * b >= Y and n % b == 1
    assert gcd(m, b) == 1
    counts["planted_points"] += 1
    for i, j, k in permutations(range(3)):
        (x, y, z), (A, B, C), R = (xyz[i], xyz[j], xyz[k]), (F[i], F[j], F[k]), scales[k]
        d = m * x
        E1 = E + A * x
        U, W = d * y - C, d * z - B
        T = d * E1 + B * C
        assert 0 < U and 0 < W and U * W == T
        assert U * z == E1 + B * y
        assert Y <= U * b * R and U * R <= b * Y
        assert T <= (1 + b) * d * Y
        assert (U + C) % d == 0 and gcd(U, d) == 1
        assert (U + C) // d == y and (T // U + B) // d == z
        counts["oriented_slices"] += 1


for b in range(2, 17):
    for _ in range(500):
        xyz = tuple(sorted(rng.randrange(2, 10**6) for _ in range(3)))
        e = rng.randrange(1, 10**10)
        check_expansion(b, e, xyz)
        xyz = tuple(x * b + 1 for x in xyz)
        baseline = digit_scale(prod(xyz), b) * b**8
        m = (3 * baseline // (2 * b * prod(xyz))) * b + 1
        check_planted(b, m, xyz)

for b in (2, 3, 4, 5, 6, 7):
    for lengths in combinations_with_replacement((1, 2), 3):
        scales = [b**i for i in lengths]
        coefs, _ = coeffs(b, *scales)
        # Integer numerators of vectors inside the small cube.
        seen = set()
        for ijk in product(*(range(-(S // 4), S // 4 + 1) for S in scales)):
            val = sum(x * y for x, y in zip(ijk, coefs))
            assert val not in seen
            seen.add(val)
            counts["distinct_forms"] += 1

for t in range(3, 7):
    for lengths in combinations_with_replacement(range(1, 21), t):
        S = sum(lengths)
        h = S - 2 * sum(lengths[:t-3])
        assert t * h >= (6 - t) * S >= 0
        if t == 6:
            assert h >= lengths[-1] - lengths[0]
            if 12 * h <= S:
                assert prod(lengths[:3]) * 12**3 >= S**3
        counts[f"t{t}_width_vectors"] += 1

for H3, H2, H1 in combinations_with_replacement(range(1, 61), 3):
    assert H3**9 * H1**3 <= (H1 * H2 * H3)**4
    assert min(H1, H2**2)**3 <= (H1 * H2)**2
    counts["ordered_box_checks"] += 1

assert counts["planted_points"] == 7500
assert counts["oriented_slices"] == 45000
print(json.dumps(counts, indent=2, sort_keys=True))
