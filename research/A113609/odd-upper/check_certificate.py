"""Recompute the odd-exponent cover and the two primality certificates with Python integers."""

from math import gcd, isqrt, prod
from pathlib import Path
import re

W = 8 * (2**64 - 1)
OLD = [7, 13, 241, 97, 673]
FERMAT_FACTORS = [3, 5, 17, 257, 641, 65537, 6700417]
# Each row gives the modulus q, its period, the targeted exponent, and p mod q.
ROWS = [
    (11, 5, 1, 9), (31, 10, 7, 23), (41, 20, 13, 5), (61, 60, 23, 44),
    (1321, 60, 43, 1193), (151, 30, 19, 135), (331, 15, 14, 165),
]


def check(test, what):
    if not test:
        raise ValueError(what)


def prime_by_trial(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def crt(equations):
    value, modulus = 0, 1
    for residue, m in equations:
        value += modulus * ((residue - value) * pow(modulus, -1, m) % m)
        modulus *= m
    return value, modulus


def lean_number(source, name):
    pattern = rf"\bdef {name} : ℕ := (\d+)"
    return int(re.search(pattern, source).group(1))


def main():
    check(8 * prod(FERMAT_FACTORS) == W, "factorization of W")
    old_period = W * prod(OLD)
    old_count = prod(q - 1 for q in OLD)
    check(old_count == 1114767360, "old residue count")
    phi_W = 4 * prod(q - 1 for q in FERMAT_FACTORS)
    check(phi_W == 2**47 * 3 * 5 * 17449 and prime_by_trial(17449), "totient of W")

    seed, new_period = crt((p_res, q) for q, _, _, p_res in ROWS)
    check((seed, new_period) == (5917965076835, 56308742593741), "seven congruences")
    check(gcd(new_period, old_period) == gcd(seed, new_period) == 1, "cover coprimality")
    for q, period, target, p_res in ROWS:
        actual_period = next(e for e in range(1, 61) if pow(p_res, e, q) == 1)
        check(actual_period == period and (pow(p_res, target, q) + 2) % q == 0, "row")
        check(q % 17 != 1, "upper prime could be 1 mod 17")
    for a in range(60):
        if gcd(a, 60) == 1:
            check(sum((pow(seed, a, q) + 2) % q == 0 for q, *_ in ROWS) == 1, "unit cover")
    print(f"Covered all 16 units modulo 60. CRT seed {seed} modulo {new_period}.")
    # With the sign reversed, a failed upper power would force p to be a table prime.
    for b in range(1, 60, 2):
        if gcd(b, 15) == 1:
            check(any(pow(-seed, b, q) == 2 for q, *_ in ROWS), "upper-base cover")
    both = old_period * new_period
    u_pair, pair_mod = crt([(1, old_period), (new_period-seed, new_period)])
    check(pair_mod == both and u_pair == 5750607039211444134308913352449552548058001, "upper CRT")
    check(gcd(u_pair, both) == gcd(both-1, 15*both) == 1, "primitive pair progressions")
    check(both % 3 == both % 5 == 0 and both % 9 != 0 and both % 25 != 0, "valuations")
    print("Verified the reflected cover and both progressions for the pair exclusion.")
    print(f"Old admissible tuples = {old_count}; phi(W) = {phi_W}.")

    factors = sorted({2, *FERMAT_FACTORS, *OLD, *(q for q, *_ in ROWS)})
    check(all(prime_by_trial(q) for q in factors), "composite support entry")
    marker = 51 * prod(factors) + 1
    src = Path(__file__).with_name("OddExclusion.lean").read_text(encoding="utf-8")
    check(marker == lean_number(src, "marker"), "marker in Lean")
    # 51 = 3*17, both in factors. These Lucas congruences prove primality.
    check(pow(3, marker-1, marker) == 1, "Lucas power")
    check(all(pow(3, (marker-1)//q, marker) != 1 for q in factors), "Lucas order")
    phi = marker * (marker-1)
    fixed = old_period * new_period * marker**2
    check(phi**3 % fixed == 0, "fixed prime divisors")
    for q in [*factors, marker]:
        check(phi % q == 0 and pow(3, phi//q, marker**2) != 1, "marker-square obstruction")
    print(f"marker = {marker}; verified Lucas primality and {len(factors)+1} obstructions.")
    print(f"Exponent limit 250^200 * 2^55 has {len(str(250**200 * 2**55))} decimal digits.")

    fresh = [q for q in range(2, 101) if prime_by_trial(q) and fixed % q]
    conditions = [(old_period-1, old_period), (seed, new_period), (1, marker**3)]
    conditions += [(q-1, q*q) for q in fresh]
    first, stride = crt(conditions)
    n = first + 7 * stride
    concrete = Path(__file__).with_name("ConcretePrime.lean").read_text(encoding="utf-8")
    check(n == lean_number(concrete, "examplePrime"), "example in Lean")
    u = lean_number(concrete, "witness")
    t = lean_number(concrete, "witnessPower")
    check(n > 1 and (marker**3)**2 > n and gcd(t-1, n) == 1, "prime-factor bound")
    check(pow(u, marker**2, n) == t and pow(t, marker, n) == 1, "order certificate")
    check(all(n % m == r for r, m in conditions), "example congruences")
    print(f"Fresh primes for E=100: {fresh}")
    print(f"Verified primality of the {len(str(n))}-digit example in the all-minus-one old class.")
    print(f"p = {n}")


if __name__ == "__main__":
    main()
