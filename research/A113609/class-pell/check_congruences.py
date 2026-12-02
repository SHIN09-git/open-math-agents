"""Replay the congruence certificates with Python's integer arithmetic."""
from math import gcd, isqrt, prod

MODULUS = 2**64 - 1
SEED = 12576017419215635147
EXCEPTIONAL = 39028039587479

# period, class of the odd exponent, forced prime, second modulus,
# divisor of b, test exponent, rejected left-hand residue.
COVER = [
    (4, 3, 5, 17, 2, 8, 16),
    (8, 5, 17, 257, 2, 16, 256),
    (16, 9, 257, 65537, 2, 32, 65536),
    (32, 17, 65537, 641, 2, 64, 640),
    (64, 33, 641, 5, 1, 1, 4),
    (64, 1, 6700417, 641, 1, 40, 154),
]


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def check_cover():
    primes = [3] + [row[2] for row in COVER]
    assert all(prime(q) for q in primes) and prod(primes) == MODULUS
    assert [SEED % q for q in primes] == [2] * 6 + [primes[-1] - 2]
    assert gcd(SEED, MODULUS) == 1 and pow(SEED, 64, MODULUS) == 1
    odd = range(1, 64, 2)
    classes = {pow(SEED, t, MODULUS) for t in odd}
    assert len(classes) == 32 and all(c % 3 == 2 for c in classes)
    for u in odd:
        (_, _, q, m, e, k, value), = [row for row in COVER if u % row[0] == row[1]]
        n = pow(SEED, u, MODULUS) + 2
        assert n % q == 0 and MODULUS % m == 0
        assert e == 1 or (e == 2 and q % 3 == 2 and n % 3 == 1)
        assert pow(q, e * k, m) == 1 and pow(n, k, m) == value != 1
    lifts = [SEED + 2 * j * MODULUS for j in range(4)]
    assert all(gcd(t, 8 * MODULUS) == 1 for t in lifts)
    assert sorted(t % 24 for t in lifts) == [5, 11, 17, 23]
    print("32 distinct classes, 32 odd exponent residues, four lifts mod 24: OK")


def check_fixed_primes():
    assert prime(330623) and 330623 % 24 == 23
    assert 330624**2 - 330623 * 575**2 == 1 and 575 % 330623 != 0
    # Lucas certificate for the large prime, using the factorization of P - 1.
    p = EXCEPTIONAL
    factors = [2, 421, 3187, 3617, 4021]
    assert prod(factors) == p - 1 and all(prime(q) for q in factors)
    assert pow(13, p - 1, p) == 1
    assert all(gcd(pow(13, (p - 1) // q, p) - 1, p) == 1 for q in factors)
    assert p % 24 == 23 and 3284876 == 4 * 7 * 17 * 67 * 103
    for ell, q, period in [(2, 3187, 2), (7, 421, 2), (17, 137, 34),
                           (67, 4021, 2), (103, 122777, 1192)]:
        assert prime(ell) and prime(q) and (q - 1) % ell == 0
        assert pow(p, period, q) == 1 and period % 2 == 0
        possible = [j for j in range(1, period, 2)
                    if pow(pow(p, j, q) + 2, (q - 1) // ell, q) in (0, 1)]
        assert possible == ([17] if ell == 17 else [])
        assert all(period % ell == 0 and j % ell == 0 for j in possible)
        print(f"ell={ell}, q={q}, period={period}, odd classes before gcd test={possible}")
    print("Fixed-prime congruences and the small Pell point: OK")


if __name__ == "__main__":
    check_cover()
    check_fixed_primes()
