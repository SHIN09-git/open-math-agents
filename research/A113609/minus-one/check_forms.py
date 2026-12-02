"""Check the order of an ideal class of discriminant -8P using integer arithmetic."""

from math import isqrt, prod

P = 4230142081893538212272225801613145754999
T = 65039542448371653749
ORDER = 54126734555396878100
FACTORS = {2: 2, 5: 2, 11: 2, 17: 1, 157: 1, 1289: 1, 10501: 1, 123821: 1}
UNIT = (1, 0)
IDEAL = (11, 4)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def prime_by_trial(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def extended_gcd(a, b):
    """Return g >= 0 and x, y such that xa+yb=g."""
    x, next_x, y, next_y = 1, 0, 0, 1
    while b:
        quotient, remainder = divmod(a, b)
        a, b = b, remainder
        x, next_x = next_x, x - quotient * next_x
        y, next_y = next_y, y - quotient * next_y
    if a < 0:
        return -a, -x, -y
    return a, x, y


def reduce_form(a, u):
    """Canonical reduced form [a, 2u, c] with ac=u²+2P."""
    while True:
        u %= a
        if 2 * u > a:
            u -= a
        c, remainder = divmod(u * u + 2 * P, a)
        check(remainder == 0, "nonintegral trailing coefficient")
        if a < c:
            return a, u
        if a == c:
            return a, abs(u)
        a, u = c, -u


def compose(first, second):
    """Multiply (a,u+theta) and (b,v+theta), where theta²=-2P."""
    a, u = first
    b, v = second
    d, m, n = extended_gcd(a, b)
    g, k, ell = extended_gcd(d, u + v)
    # A combination of the three generators with theta coefficient g.
    numerator = k * (m * a * v + n * b * u) + ell * (u * v - 2 * P)
    leading, rem_a = divmod(a * b, g * g)
    middle, rem_u = divmod(numerator, g)
    check(rem_a == rem_u == 0, "nonintegral product ideal")
    return reduce_form(leading, middle)


def ideal_power(base, exponent):
    result = UNIT
    while exponent:
        if exponent % 2:
            result = compose(result, base)
        base = compose(base, base)
        exponent //= 2
    return result


def main():
    modulus = 8 * (2**64 - 1)
    check(P % modulus == modulus - 1 and P + 2 == T * T, "prime or Pell data")
    check((P + 1)**2 - P * T**2 == 1 and 0 < T < P, "Pell point")
    check(reduce_form(*IDEAL) == IDEAL, "input reduced form")
    check(all(prime_by_trial(q) for q in FACTORS), "composite factor")
    check(prod(q**e for q, e in FACTORS.items()) == ORDER, "order factorization")
    check(ideal_power(IDEAL, ORDER) == UNIT, "the power at ORDER is nonprincipal")
    print(f"P = {P}; (P+1)/(8M) = {(P+1)//modulus}")
    print(f"ideal {IDEAL}, I^{ORDER} = {UNIT}")
    for q in FACTORS:
        witness = ideal_power(IDEAL, ORDER // q)
        check(witness != UNIT, f"order can be divided by {q}")
        print(f"I^(ORDER/{q}) = {witness}")
    bound = isqrt(8 * P // 3)
    check(3 * bound**2 <= 8 * P < 3 * (bound + 1)**2, "leading coefficient bound")
    upper = bound.bit_length() * bound
    index = upper // ORDER
    check(index == 131, "class-number index bound")
    candidates = sorted(set(FACTORS) | {q for q in range(2, index + 1) if prime_by_trial(q)})
    lifts = [q for q in candidates if q != 2 and (P+1) % q == 0 and (P+1) % (q*q)]
    check(len(candidates) == 36 and lifts == [3, 7, 17, 73], "prime candidate lists")
    print(f"B = {bound}; bit length = {bound.bit_length()}; h <= {upper}; h/ORDER <= {index}")
    print(f"possible prime divisors of b ({len(candidates)}) = {candidates}")
    print(f"Pell eliminates 2; square-modulus test eliminates {lifts}; 31 remain")


if __name__ == "__main__":
    main()
