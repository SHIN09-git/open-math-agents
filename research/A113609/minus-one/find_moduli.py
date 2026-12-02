"""Reconstruct the auxiliary primes for P and compare every row with the Lean data."""

from ast import literal_eval
from math import gcd, isqrt
from pathlib import Path

from check_forms import FACTORS, P, prime_by_trial


def prime_divisors(n):
    return {d for d in range(2, n + 1) if n % d == 0 and prime_by_trial(d)}


def sieve_row(ell, k):
    q = k * ell + 1
    if not prime_by_trial(q):
        return None
    divisors = prime_divisors(k) | {ell}
    root = next(g for g in range(2, q) if all(pow(g, (q - 1) // d, q) != 1 for d in divisors))
    order = q - 1
    for d in divisors:
        while order % d == 0 and pow(P, order // d, q) == 1:
            order //= d
    e = order // gcd(2, order)
    v = order // ell if order % ell == 0 else 0
    w = pow(root, ell, q)
    targets = {0} | {pow(w, i, q) for i in range(k)}
    survivors = {t - 2 for t in targets if pow(t - 2, e, q) == pow(P, e, q)}
    if not survivors:
        return [q, k, w, e, v, []]
    if not v:
        return None

    # The base has order ell. Recover each permitted a modulo ell.
    g = pow(P, v, q)
    width = isqrt(ell) + 1
    baby = {pow(g, i, q): i for i in range(width)}
    step = pow(g, -width, q)
    residues = set()
    for z in survivors:
        value = pow(z, v, q)
        for i in range(width + 1):
            if value in baby:
                residues.add((width * i + baby[value]) % ell)
                break
            value = value * step % q
        else:
            raise ValueError(f"missing logarithm for ell={ell}, q={q}")
    return [q, k, w, e, v, sorted(residues)]


def select_rows(ell):
    seen = []
    best = []
    cost = 37
    for k in range(2, 37, 2):
        if k >= cost:
            break
        row = sieve_row(ell, k)
        if row is None:
            continue
        nonzero = set(row[-1]) - {0}
        if not nonzero:
            return [row]
        for previous in seen:
            if k + previous[1] < cost and nonzero.isdisjoint(previous[-1]):
                best = [previous, row]
                cost = k + previous[1]
        seen.append(row)
    if not best:
        raise ValueError(f"no certificate for ell={ell} with cost at most 36")
    return best


def main():
    candidates = sorted(set(FACTORS) | {i for i in range(2, 132) if prime_by_trial(i)})
    batches = []
    for ell in candidates:
        if ell == 2 or ((P + 1) % ell == 0 and (P + 1) % ell**2 != 0):
            continue
        first, *rest = select_rows(ell)
        batches.append([ell, first, rest])
    lean = Path(__file__).with_name("FixedMinusOne.lean").read_text(encoding="utf-8")
    literal = lean.split("private def batches : List Batch :=", 1)[1].strip().split("\n\n", 1)[0]
    expected = literal_eval(literal.replace("⟨", "[").replace("⟩", "]"))
    if batches != expected:
        raise ValueError("reconstructed rows differ from the Lean certificate")
    count = sum(1 + len(rest) for _, _, rest in batches)
    print(f"Reconstructed all {count} Lean rows for {len(batches)} prime divisors of b, using k <= 36.")


if __name__ == "__main__":
    main()
