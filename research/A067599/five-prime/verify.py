"""Reconstruct every surviving candidate with arbitrary-precision integers.

Only an independent arithmetic check of the stored ledgers. Rebuild and
run both C++ programs for complete enumeration; see README.md.
"""
from pathlib import Path
from math import isqrt
import json

ROOT = Path(__file__).resolve().parent


def must(test):
    if not test:
        raise ValueError('inconsistent transcript')


def prime(q):
    return q >= 2 and all(q % r for r in range(2, isqrt(q) + 1))


def read(name):
    lifts, entries = [], {}
    for row in (ROOT / name).read_text('ascii').splitlines():
        parts = row.split()
        if parts[0] == 'lift':
            must(len(parts) == 11)
            lifts.append(tuple(map(int, parts[1:])))
            continue
        must(parts[0] == 'e' and len(parts) % 2 == 0)
        record = dict(zip(parts[::2], map(int, parts[1::2])))
        key = record['e']
        must(key not in entries and record['hits'] == 0)
        entries[key] = record
    must(set(entries) == set(range(3, 12)))
    for key, data in entries.items():
        must(data['prime'] == sum(v[-1] == key for v in lifts))
    must(len(lifts) == len(set(lifts)))
    return sorted(lifts), entries


def check(vals):
    p, a, q, b, r, c, s, d, t, e = vals
    must(2 <= p < q < r < s < t <= 22239)
    must(3 <= e <= 11 and min(vals[1::2]) >= 1 and max(vals[1::2]) <= 39)
    must(all(map(prime, vals[::2])))
    code = int(''.join(map(str, vals)))
    h = p**a * t**e
    product = h * q**b * r**c * s**d
    must(code % h == 0 and code % (q**b) != 0 and code != product)
    return dict(fields=vals, encoding=code, product=product,
                outer=h, remainder_qb=code % q**b)


def main():
    lifts, core = read('search.txt')
    alt, audit = read('audit.txt')
    must(alt == lifts and len(lifts) == 3)
    must(2**39 > 40 * 10**10 and 11**11 > 12 * 10**10)
    must(22240**3 > 11 * 10**12 and 14**9 > 11 * 10**9)
    res = dict(lifts=[check(v) for v in lifts],
               counts=dict(core=sum(v['lifts'] for v in core.values()),
                           audit=sum(v['quotients'] for v in audit.values())))
    print(json.dumps(res, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
