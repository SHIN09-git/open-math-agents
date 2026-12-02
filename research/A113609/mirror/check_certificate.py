"""Independently check the finite integer certificates for the simultaneous residue class."""
from ast import literal_eval
from math import isqrt, prod
from pathlib import Path
import re


def require(value, message):
    if not value:
        raise ValueError(message)


K = 8 * (2**64 - 1) * prod((7, 13, 241, 97, 673, 11, 31, 41, 61, 1321, 151, 331))
P = 9 * K - 1
H = 6923184157623555300012
BIG = 3539460203284026227
SOURCE = Path(__file__).with_name("FirstPrime.lean").read_text(encoding="utf-8")


def trial_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def check_lucas():
    pattern = (r"private theorem prime_(\d+) : Nat.Prime (\d+) := by\s+"
               r"apply lucasList \(base := (\d+)\) (\[[^\]]+\])")
    primes = set()
    for claimed, repeated, base, raw_factors in re.findall(pattern, SOURCE):
        n, g = int(claimed), int(base)
        factors = literal_eval(raw_factors)
        require(n == int(repeated) and prod(factors) == n - 1, "Lucas factorization")
        require(all(q in primes or (q < 50000 and trial_prime(q)) for q in factors), "Lucas prime factor")
        require(pow(g, n - 1, n) == 1, "Lucas full power")
        require(all(pow(g, (n - 1) // q, n) != 1 for q in factors), "Lucas order")
        primes.add(n)
    require(P in primes and BIG in primes, "named primes")
    return primes


def check_row(row, ell, primes):
    q, k, w, e, v, residues = row
    require(q in primes or (q < 50000 and trial_prime(q)), "auxiliary primality")
    require(q - 1 == ell*k and 0 < k and pow(w, k, q) == 1, "subgroup size")
    require(all(pow(w, i, q) != 1 for i in range(1, k)), "subgroup order")
    pe = pow(P, e, q)
    require(pe*pe % q == 1, "odd power test")
    g = pow(P, v, q)
    if v:
        require(g != 1 and pow(g, ell, q) == 1, "projected exponent")
    require(all(0 <= u < ell for u in residues), "residue range")
    images = {pow(g, u, q) for u in residues}
    targets = [0, *(pow(w, i, q) for i in range(k))]
    for t in targets:
        z = (t - 2) % q
        if pow(z, e, q) == pe:
            require(v and pow(z, v, q) in images, "uncovered target")


def main():
    primes = check_lucas()
    require(H == 2**2 * 3 * 163 * BIG, "form order factorization")
    bound = isqrt(8*P // 3)
    index = bound.bit_length()*bound // H
    require(index == 180, "class number index bound")
    divisors = [229963, 23518513, 131, 64375098497, 173, 193, 653, 37]
    for i, d in enumerate(divisors, 1):
        n = i*K - 1
        require(1 < d < n and n % d == 0, "smaller multiplier")

    raw = SOURCE.split("private def batches : List Batch :=", 1)[1].split("local macro", 1)[0]
    batches = literal_eval(raw.strip().replace("⟨", "[").replace("⟩", "]"))
    possible = {q for q in range(2, index+1) if trial_prime(q)} | {BIG}
    lifted = {q for q in possible - {2} if (P+1) % q == 0 and (P+1) % (q*q) != 0}
    require({s[0] for s in batches} == possible - lifted - {2}, "divisor coverage")
    for ell, first, rest in batches:
        rows = [first, *rest]
        for row in rows:
            check_row(row, ell, primes)
        common = set.intersection(*(set(row[-1]) for row in rows))
        require(not common - {0}, "compatible nonzero exponent residue")

    for j, q in enumerate((751, 20143, 751)):
        n = (pow(P, j, q) + 2) % q
        require(trial_prime(q) and pow(P, 3, q) == 1, "square-test period")
        require(pow(n, (q-1)//2, q) == q-1, "quadratic nonresidue")
    print("The two period-three moduli exclude squares for every lower exponent.")
    require(303**3 * (10**257 + 2) < 100**3 * K**6, "lower-power inequality")
    require(468906 * (3*10**80 + 1) < K*K, "base rectangle")
    require(2521 * 25 * 10**36 * 186 < K, "reduced cofactors")
    require(K * (25*10**36 + 1) <= 3*10**80 < 2**268, "real-logarithm thresholds")
    print(f"K = {K}. Checked the three numerical bounds.")
    print(f"P = {P}. Checked primality and all eight smaller multipliers.")
    print(f"Checked {len(primes)} Lucas certificates. B = {bound}, class index <= {index}.")
    print(f"{len(possible)} possible prime divisors; 2 excluded by parity, {len(lifted)} by lifting.")
    print(f"Checked {sum(1+len(s[2]) for s in batches)} modular rows for {len(batches)} prime divisors.")
    big = batches[-1]
    require(big[0] == BIG and len(big[2]) == 1, "large divisor pair")
    print(f"The two rows for {BIG} have {len(big[1][-1])} and {len(big[2][0][-1])} disjoint residues.")


if __name__ == "__main__":
    main()
