"""Verify every two-prime candidate with at most 32,000 decimal digits in q.

Each row gives a proper divisor or a Fermat witness. Optional gmpy2 speeds up
modular exponentiation. The built-in Python implementation gives the same test.
"""
import csv
from collections import Counter
from math import gcd
from pathlib import Path

try:
    from gmpy2 import powmod
except ImportError:
    powmod = pow


FAMILIES = {3: (370, 2177, 666, 930), 7: (740, 2391, 136, 199)}
MAX_DIGITS = 32_000


def verify(path):
    expected = {
        (p, t): d
        for p, (_, _, first, step) in FAMILIES.items()
        for t, d in enumerate(range(first, MAX_DIGITS + 1, step))
    }
    counts = Counter()
    with path.open(encoding="utf-8-sig", newline="") as source:
        for row in csv.DictReader(source, delimiter="\t"):
            p, t = int(row["prefix_prime"]), int(row["t"])
            digits = expected.pop((p, t), None)
            if digits is None or digits != int(row["q_digits"]):
                raise ValueError(f"Unexpected or duplicate candidate {(p, t)}")
            coefficient, denominator, _, _ = FAMILIES[p]
            scale = 10**digits
            q, remainder = divmod(coefficient * scale + 1, denominator)
            if remainder or not scale // 10 <= q < scale:
                raise ValueError(f"Invalid candidate {(p, t)}")
            value = int(row["value"])
            kind = row["certificate"]
            if kind == "divisor":
                valid = 1 < value < q and q % value == 0
            elif kind == "fermat":
                valid = (1 < value < q and gcd(value, q) == 1
                         and powmod(value, q - 1, q) != 1)
            else:
                raise ValueError(f"Unknown certificate kind {kind}")
            if not valid:
                raise ValueError(f"Invalid {kind} certificate for {(p, t)}")
            counts[p, kind] += 1
    if expected:
        raise ValueError(f"Missing {len(expected)} candidates")
    return counts


if __name__ == "__main__":
    counts = verify(Path(__file__).with_name("two-prime-certificates.tsv"))
    for prime in FAMILIES:
        print(f"p={prime}: {counts[prime, 'divisor']} divisor, "
              f"{counts[prime, 'fermat']} Fermat")
    print(f"All {sum(counts.values())} candidates are composite.")
