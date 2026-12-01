"""Screen Reinhart's 21 entries (2024, L1) plus the extra entry from 2025.
For entries above 10^8 congruent to 3 mod 4, compute the first positive
Pell solution modulo 2D and modulo small primes without expanding x or y.
Usage: python check_table.py
"""
import json
from math import isqrt, prod

LISTED = [
    46, 430, 1817, 58254, 209991, 1752299, 3124318, 4099215,
    5374184665, 6459560882, 16466394154, 20565608894, 25666082990,
    117477414815, 125854178626, 1004569189366, 1188580642033,
    15826129757609, 18803675974841, 20256129307923, 39028039587479,
    331914313984493,
]


def factor(n):
    factors = []
    k = 2
    while k * k <= n:
        while n % k == 0:
            factors.append(k)
            n //= k
        k = 3 if k == 2 else k + 2
    if n > 1:
        factors.append(n)
    return factors


def first_pell_mod(d, modulus):
    """Numerator and denominator of the convergent immediately before 2a0."""
    assert d % 4 == 3 and isqrt(d)**2 != d
    root = isqrt(d)
    offset, div, a = 0, 1, root
    x0, x1, y0, y1 = 0, 1, 1, 0
    count = 0
    while True:
        x0, x1 = x1, (a * x1 + x0) % modulus
        y0, y1 = y1, (a * y1 + y0) % modulus
        offset = a * div - offset
        div = (d - offset**2) // div
        a = (root + offset) // div
        count += 1
        if a == 2 * root:
            assert count % 2 == 0 and (x1*x1-d*y1*y1-1) % modulus == 0
            return x1, y1, count


def main():
    # Include the ramified primes as well as small trial divisors. Two
    # distinct prime divisors certify that a neighbor cannot be a prime power.
    small = [k for k in range(2, 128) if factor(k) == [k]]
    rows = []
    for d in LISTED:
        if d <= 10**8 or d % 4 != 3:
            continue
        factors = factor(d)
        primes = sorted(set(factors + small))
        modulus = 2 * d * prod(primes)
        x, y, count = first_pell_mod(d, modulus)
        rows.append({
            "D": d, "factors": factors, "period": count, "y_mod_2D": y % (2*d),
            "x_minus_1_divisors": [p for p in primes if (x-1) % p == 0],
            "x_plus_1_divisors": [p for p in primes if (x+1) % p == 0],
        })
    print(json.dumps({"listed": len(LISTED), "rows": rows}, indent=2))


if __name__ == "__main__":
    main()
