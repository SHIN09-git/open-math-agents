"""Exact two-filter search for d = a*10^k; Python 3 standard library.

Optional --six-tail recomputes the 140-million-digit certificate with gmpy2.
"""
import argparse
import hashlib
import json


def logarithm_steps(scale):
    """Outward integer bounds for scale*log(a), for every 1 <= a <= 10."""
    bounds = [(0, 0), (0, 0)]
    lo = hi = 0
    for a in range(1, 10):
        h = 2 * a + 1
        v = scale // h
        terms = total = 0
        while v:
            total += v // (2 * terms + 1)
            terms += 1
            v //= h * h
        # log((a+1)/a) = 2*atanh(1/h). Each floor loses < 1 unit.
        # The scaled remaining geometric tail is < 1/(1-1/h^2) < 2.
        lo += 2 * total
        hi += 2 * (total + terms + 2)
        bounds.append((lo, hi))
    return bounds


def log10_floors(max_zeros):
    q = 10 ** (max_zeros + 5)
    bounds = logarithm_steps(q * 10**15)
    result = {}
    ten_lo, ten_hi = bounds[10]
    for a in range(2, 10):
        lo, hi = bounds[a]
        p = q * lo // ten_hi
        if q * hi >= (p + 1) * ten_lo:
            raise ArithmeticError("increase the series working precision")
        result[a] = p
    return q, result


def search(max_zeros):
    q, log_floors = log10_floors(max_zeros)
    results = []
    for a in range(2, 10):
        p = log_floors[a]
        d = a
        count = 0
        hits = []
        for k in range(1, max_zeros + 1):
            d *= 10
            low = k*q + p
            high = low + 1
            first = (d-1)*q // high + 1
            last = (d*q-1) // low
            for s in range(first, last + 1):
                if s*low < (d-1)*q or s*high > d*q:
                    raise ArithmeticError(f"ambiguous length for {a=}, {k=}")
                count += 1
                if pow(a, s, 9) == s % 9:
                    hits.append({"k": k, "s": str(s)})
        results.append({"a": a, "length_pass": count, "both": hits})
    return results


def six_tail():
    import gmpy2
    s = 613_612_926
    k = 140_000_000
    residue = gmpy2.powmod(6, s, gmpy2.mpz(10)**k)
    digits = residue.digits(10).zfill(k).encode("ascii")
    digest = hashlib.sha256(digits).hexdigest()
    counts = [digits.count(48+i) for i in range(10)]
    digit_sum = sum(i*n for i, n in enumerate(counts))
    if sum(counts) != k or digit_sum <= s:
        raise ArithmeticError("suffix does not exclude this candidate")
    return {"base": 6, "exponent": s, "suffix_digits": k, "counts": counts,
            "digit_sum": digit_sum, "sha256_padded_ascii": digest}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--max-zeros", type=int, default=2000)
    cli.add_argument("--six-tail", action="store_true")
    cli.add_argument("--json", action="store_true")
    args = cli.parse_args()
    if args.six_tail:
        print(json.dumps(six_tail(), indent=2))
    else:
        report = search(args.max_zeros)
        if args.json:
            print(json.dumps(report, indent=2))
        else:
            for row in report:
                print(f"a={row['a']}: length={row['length_pass']},"
                      f" both={[v['k'] for v in row['both']]}")

