"""Recompute the low-decimal-digit certificates for the two first endpoints.

Requires gmpy2. For a quick implementation check use --digits 128.
The canonical residue is left-padded to exactly --digits ASCII digits for hashing.
"""
import argparse
import hashlib
import json
import time

import gmpy2


def certificate(name, digits):
    d, s = {"lower": (9_999_999_990, 999_999_999),
            "upper": (10_000_000_136, 1_000_000_013)}[name]
    base = d // 10 if name == "lower" else d
    tic = time.monotonic()
    print(f"{name}: computing residue of {base}^{s} modulo 10^{digits}", flush=True)
    modulus = gmpy2.mpz(10) ** digits
    residue = gmpy2.powmod(base, s, modulus)
    del modulus
    print(f"{name}: residue computed after {time.monotonic()-tic:.1f}s; converting to decimal",
          flush=True)
    raw = residue.digits(10).zfill(digits).encode("ascii")
    del residue
    # Read small pieces so that the independent checksum and digit count are portable.
    frequencies = [0] * 10
    digest = hashlib.sha256()
    for index in range(0, len(raw), 1_000_000):
        piece = raw[index:index+1_000_000]
        digest.update(piece)
        for digit in range(10):
            frequencies[digit] += piece.count(48+digit)
    total = sum(i*n for i, n in enumerate(frequencies))
    assert len(raw) == digits and sum(frequencies) == digits
    if digits <= 1000:
        assert int(raw) == pow(base, s, 10**digits)
    record = dict(endpoint=name, d=d, exponent=s, tested_base=base, suffix_digits=digits,
                  digit_counts=frequencies, digit_sum=total, excess=total-s,
                  first_32=raw[:32].decode(), last_32=raw[-32:].decode(), sha256=digest.hexdigest())
    print(json.dumps(record), flush=True)
    return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--digits", type=int, default=225_000_000)
    parser.add_argument("--endpoint", choices=["lower", "upper", "both"], default="both")
    parser.add_argument("--output", help="write certificate records as JSON")
    args = parser.parse_args()
    if args.digits <= 0:
        parser.error("--digits must be positive")
    names = ["lower", "upper"] if args.endpoint == "both" else [args.endpoint]
    records = [certificate(name, args.digits) for name in names]
    if args.output:
        from pathlib import Path
        Path(args.output).write_text(json.dumps(records, indent=2)+"\n", encoding="utf-8")
