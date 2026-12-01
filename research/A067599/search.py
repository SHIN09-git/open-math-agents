"""Search for fixed points of OEIS A067599 on 2 <= n < 10**digits.

Run with Python 3, for example: python search.py 12
Sequence definition: https://oeis.org/A067599
"""
from argparse import ArgumentParser
from bisect import bisect_right
from math import gcd, isqrt


def cube_root(value):
    """Return the integer cube root rounded down."""
    if value < 8:
        return int(value > 0)
    root = 1 << ((value.bit_length() + 2) // 3)
    while True:
        next_root = (2 * root + value // (root * root)) // 3
        if next_root >= root:
            return root
        root = next_root


def primes_up_to(limit):
    flags = bytearray([1]) * (limit + 1)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            start = p * p
            flags[start::p] = bytes(1 + (limit - start) // p)
    return [p for p in range(2, limit + 1) if flags[p]]


def is_prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % p for p in range(3, isqrt(n) + 1, 2))


def last_prime(m, exponent, scale, constant, lo, hi):
    """Look for the positive integer root of m*q**exponent = scale*q + constant."""
    if exponent == 1:
        if m <= scale:
            return None
        q, remainder = divmod(constant, m - scale)
        return q if remainder == 0 and lo <= q <= hi else None

    if exponent == 2:
        discriminant = scale * scale + 4 * m * constant
        root = isqrt(discriminant)
        if root * root != discriminant:
            return None
        q, remainder = divmod(scale + root, 2 * m)
        return q if remainder == 0 and lo <= q <= hi else None

    def difference(q):
        return m * q**exponent - scale * q - constant

    # constant > 0. Dividing by q gives an increasing left side
    # m*q**(exponent-1) and a decreasing right side scale + constant/q.
    if difference(lo) > 0 or difference(hi) < 0:
        return None
    while lo < hi:
        mid = (lo + hi) // 2
        if difference(mid) < 0:
            lo = mid + 1
        else:
            hi = mid
    return lo if difference(lo) == 0 else None


def fixed_points(digits):
    limit = 10**digits - 1
    # Every prime before the last needs room for itself, a larger prime,
    # and both exponents in the decimal encoding.
    prefix_bound = min(isqrt(limit), 10**max(0, digits // 2 - 1) - 1)
    prefix_primes = primes_up_to(prefix_bound)
    found = []

    def visit(m, prefix, previous_prime):
        least = previous_prime + 1
        least_digits = len(str(least))
        prefix_digits = len(str(prefix)) if prefix else 0

        # Close this prefix with exactly one prime power q**exponent.
        # For e=1, (m-10)*q = 10*prefix*10**width+1 bounds m on both sides.
        linear_possible = 10 * prefix < m - 10 <= 100 * prefix + 1
        last_digit_divisor = gcd(m, 10)
        exponent = 1
        while m * least**exponent <= limit:
            # The encoding ends in the exponent's last decimal digit.
            wrong_parity = least > 5 and m % 2 != exponent % 2
            if ((exponent == 1 and not linear_possible) or
                    exponent % last_digit_divisor or wrong_parity):
                exponent += 1
                continue
            exponent_digits = len(str(exponent))
            scale = 10**exponent_digits
            for width in range(least_digits, digits - prefix_digits - exponent_digits + 1):
                lo = max(least, 10**(width - 1))
                if m * lo**exponent > limit:
                    break
                constant = prefix * 10**(width + exponent_digits) + exponent
                q = last_prime(m, exponent, scale, constant, lo, 10**width - 1)
                if q is not None and m * q**exponent <= limit and is_prime(q):
                    found.append(m * q**exponent)
            exponent += 1

        # Choose another nonfinal prime. All factors are in increasing order.
        width = (digits - prefix_digits) // 2 - 1
        if width < 1:
            return
        # Appending a prime p with exponent 1 gives an encoding > 10*(prefix+1)*p.
        # With at least two such blocks the multiplier is > 100*(prefix+1).
        # If m is smaller, some remaining exponent must be at least two.
        room = limit // m
        numeric_bound = cube_root(room) if m <= 100 * (prefix + 1) else isqrt(room)
        upper = min(numeric_bound, 10**width - 1)
        begin = bisect_right(prefix_primes, previous_prime)
        end = bisect_right(prefix_primes, upper)
        for index in range(begin, end):
            p = prefix_primes[index]
            p_digits = len(str(p))
            with_p = prefix * 10**p_digits + p
            value = m * p
            exponent = 1
            while value * (p + 1) <= limit:
                exponent_digits = len(str(exponent))
                if prefix_digits + 2 * p_digits + exponent_digits + 1 > digits:
                    break
                visit(value, with_p * 10**exponent_digits + exponent, p)
                value *= p
                exponent += 1

    visit(1, 0, 1)
    return sorted(found)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("digits", type=int, nargs="?", default=12)
    args = parser.parse_args()
    if args.digits < 1:
        parser.error("digits must be positive")
    print(f"2 <= n < 10^{args.digits}: {fixed_points(args.digits)}")
