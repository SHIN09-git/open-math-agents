"""Search fixed points of A067599 with exactly three distinct prime factors."""

from argparse import ArgumentParser
from collections import Counter
from csv import DictReader
from math import gcd, isqrt
from pathlib import Path


def primes_through(limit):
    sieve = bytearray([1]) * (limit + 1)
    sieve[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p :: p] = bytes((limit - p * p) // p + 1)
    return [p for p, prime in enumerate(sieve) if prime]


def place(x):
    return 10 ** len(str(x))


def repeated_heads():
    """Cover a,b >= 2, and a=1,b>=3, when the last exponent is 1."""
    from bisect import bisect_right

    primes = [v for v in primes_through(222222) if v not in (2, 5)]
    for a in range(1, 23):
        for b in range(3 if a == 1 else 2, 14):
            budget = 111111 * a * b
            for idx, p in enumerate(primes):
                pi = p ** (a - 1)
                if pi * (p + 1) ** (b - 1) > budget:
                    break
                prefix = p * place(a) + a
                for qi in range(idx + 1, bisect_right(primes, min(222222, budget // pi))):
                    q = primes[qi]
                    if pi * q ** (b - 1) > budget:
                        break
                    m = p**a * q**b
                    enc = (prefix * place(q) + q) * place(b) + b
                    den = m - 10
                    if 10 * enc < den <= 100 * enc + 1 and gcd(10 * enc, den) == 1:
                        yield p, a, q, b, m, enc


def possible_lengths(den, enc, bound):
    """All d in [1,bound] with 10*enc*10**d == -1 (mod den)."""
    step = isqrt(bound) + 1
    baby = {}
    x = 1
    for j in range(step):
        baby.setdefault(x, []).append(j)
        x = x * 10 % den
    stride = pow(x, -1, den)
    target = -pow(10 * enc, -1, den) % den
    for i in range(bound // step + 1):
        for j in baby.get(target, ()):
            d = i * step + j
            if 1 <= d <= bound:
                yield d
        target = target * stride % den


def search_heads(bound, lengths_file, certificates):
    from gmpy2 import mpz, gcd as big_gcd, powmod, primorial

    rows = []
    head_count = 0
    for p, a, q, b, m, enc in repeated_heads():
        head_count += 1
        for d in possible_lengths(m - 10, enc, bound):
            rows.append(("repeated-middle", p, a, q, b, d))
    print("repeated-middle eligible heads", head_count, "digits <=", bound)
    if lengths_file:
        for line in lengths_file.read_text(encoding="utf-8-sig").splitlines():
            p, a, q, b, d = map(int, line.split())
            assert (a == 1 and b == 2) or (a >= 2 and b == 1)
            rows.append(("single-repeat", p, a, q, b, d))
    assert len(set(rows)) == len(rows)
    sieve_product = primorial(10000000)
    small_primes = set(primes_through(222222))
    counts = Counter()
    records = ["branch\tp\ta\tq\tb\td\tdivisor_or_fermat2"]
    for branch, p, a, q, b, d in sorted(rows, key=lambda v: v[-1]):
        assert p in small_primes and q in small_primes and p < q and d >= 1
        m = p**a * q**b
        enc = ((p * place(a) + a) * place(q) + q) * place(b) + b
        power = mpz(10) ** d
        r, rem = divmod(10 * enc * power + 1, m - 10)
        assert rem == 0
        if r <= q or r < power // 10 or r >= power:
            continue
        assert m * r == (enc * power + r) * 10 + 1
        factor = int(big_gcd(r, sieve_product))
        if 1 < factor < r:
            modulus = factor * (m - 10)
            assert (10 * enc * pow(10, d, modulus) + 1) % modulus == 0
            counts[branch, "proper divisor"] += 1
            evidence = str(factor)
        elif powmod(2, r - 1, r) != 1:
            counts[branch, "base-2 Fermat failure"] += 1
            evidence = "fermat2"
        else:
            counts[branch, "undetermined"] += 1
            evidence = "undetermined"
            print("Requires primality check:", p, a, q, b, d, flush=True)
        records.append("\t".join(map(str, (branch, p, a, q, b, d, evidence))))
    if certificates:
        certificates.write_text("\n".join(records) + "\n", encoding="utf-8")
    print(dict(counts))


def wide_middle(total_digits):
    """Complete the total-digit search for b=c=1 and q>222222."""
    from flint import fmpz

    primes = primes_through(222222)
    seeds = 0
    factorizations = 0
    integral = 0
    fixed = 0
    for a in range(2, 23):
        for p in primes:
            if p in (2, 5):
                continue
            h = p**a
            A = p * place(a) + a
            if not 100 * (A + 1) < h <= 10000 * A + 1110:
                continue
            seeds += 1
            widths = total_digits - len(str(A)) - 2
            for ell in range(6, widths // 2 + 1):
                Q = 10**ell
                lo = max(222223, p + 1, Q // 10, (100 * A * Q + 20) // (h - 100) + 1)
                hi = Q - 1
                if h > 1000:
                    hi = min(hi, (1000 * A * Q + 111) // (h - 1000))
                if lo > hi:
                    continue
                for d in range(ell, widths - ell + 1):
                    V = 10 ** (d + 1)
                    constant = h * ((10 * A * Q + 1) * V + 1) + 100 * V
                    factors = fmpz(constant).factor()
                    product = 1
                    divisors = [1]
                    top = h * hi - 10
                    for prime, exponent in factors:
                        assert prime.is_prime()
                        s = int(prime)
                        product *= s**exponent
                        previous = divisors.copy()
                        power = s
                        for _ in range(exponent):
                            if power > top:
                                break
                            divisors.extend(x * power for x in previous if x * power <= top)
                            power *= s
                    assert product == constant
                    factorizations += 1
                    for den in divisors:
                        if den < h * lo - 10 or (den + 10) % h:
                            continue
                        q = (den + 10) // h
                        if not fmpz(q).is_prime():
                            continue
                        C = 10 * A * Q + 10 * q + 1
                        r, rem = divmod(C * V + 1, den)
                        if rem or r <= q or not V // 100 <= r < V // 10:
                            continue
                        integral += 1
                        assert h * q * r == int(f"{p}{a}{q}1{r}1")
                        if fmpz(r).is_prime():
                            fixed += 1
                            print("Fixed point:", h * q * r, p, a, q, r, flush=True)
        print("wide middle through exponent", a, "factorizations", factorizations, flush=True)
    print("wide middle:", seeds, "seeds,", factorizations, "factorizations,",
          integral, "integer candidates,", fixed, "fixed points")


def verify_certificates(path):
    """Recheck recorded candidates and divisors using only Python's standard library."""
    primes = set(primes_through(222222))
    seen = set()
    with path.open(encoding="utf-8", newline="") as source:
        for row in DictReader(source, delimiter="\t"):
            p, a, q, b, d = (int(row[k]) for k in ("p", "a", "q", "b", "d"))
            key = (p, a, q, b, d)
            assert key not in seen and p in primes and q in primes and p < q
            assert a > 0 and b > 0 and d > 0
            seen.add(key)
            enc = int(f"{p}{a}{q}{b}")
            m = p**a * q**b
            scale = 10**d
            r, rest = divmod(10 * enc * scale + 1, m - 10)
            assert rest == 0 and q < r and scale // 10 <= r < scale
            assert m * r == (enc * scale + r) * 10 + 1
            evidence = row["divisor_or_fermat2"]
            if evidence == "fermat2":
                assert r % 2 == 1 and pow(2, r - 1, r) != 1
            else:
                divisor = int(evidence)
                assert 1 < divisor < r and r % divisor == 0
    print("checked composite candidates:", len(seen))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("digits", type=int, nargs="?")
    parser.add_argument("--verify", type=Path, help="Recheck an existing certificate file")
    parser.add_argument("--lengths-file", type=Path, help="Output from three_prime_lengths.cpp")
    parser.add_argument("--certificates", type=Path, help="Write the integer candidates and their divisors")
    parser.add_argument("--total-digits", type=int, help="Also search q>222222 up to this total digit count")
    args = parser.parse_args()
    if args.verify:
        verify_certificates(args.verify)
        raise SystemExit
    if args.digits is None or args.digits < 1:
        parser.error("digits must be positive")
    search_heads(args.digits, args.lengths_file, args.certificates)
    if args.total_digits is not None:
        wide_middle(args.total_digits)
