"""Check A113609 for every lower prime up to a bound, without an exponent cutoff.

Use the class number and a modular sieve for odd upper exponents. Solve any
remaining Thue equations unconditionally with PARI/GP. An even upper exponent
has just one possible midpoint, the fundamental positive Pell solution.
"""
import argparse
import ast
import json
import math
import subprocess
from collections import Counter
from functools import cache


def primes_to(bound):
    flags = bytearray([1]) * (bound + 1)
    flags[:2] = bytes(2)
    for d in range(2, math.isqrt(bound) + 1):
        if flags[d]:
            flags[d * d::d] = bytes((bound - d * d) // d + 1)
    return [p for p in range(2, bound + 1) if flags[p]]


@cache
def odd_prime_factors(n):
    return [ell for ell in primes_to(n) if ell > 2 and n % ell == 0]


def class_number(p):
    # With B=2h, A*C=h^2+2p and |B|<=A<=C. At a boundary, take B>=0.
    total = 0
    bound = math.isqrt(8 * p // 3)
    for h in range(bound // 2 + 1):
        product = h * h + 2 * p
        for a in range(max(1, 2 * h), math.isqrt(product) + 1):
            if product % a == 0:
                boundary = h == 0 or 2 * h == a or a * a == product
                total += 1 if boundary else 2
    return total


def pell_point(p):
    root = math.isqrt(p)
    m, d, a = 0, 1, root
    x0, x1, y0, y1 = 0, 1, 1, 0
    while True:
        x0, x1 = x1, a * x1 + x0
        y0, y1 = y1, a * y1 + y0
        if x1 * x1 - p * y1 * y1 == 1:
            return x1, y1
        m = d * a - m
        d = (p - m * m) // d
        a = (root + m) // d


@cache
def auxiliary_primes(period, ell):
    result = set()
    for a in range(1, math.isqrt(period) + 1):
        if period % a:
            continue
        for d in (a, period // a):
            q = d + 1
            if d % ell == 0 and all(q % k for k in range(2, math.isqrt(q) + 1)):
                result.add(q)
    return sorted(result)


@cache
def allowed_powers(q, ell):
    return {pow(x, ell, q) for x in range(q)}


def modular_cover(p, ell, period):
    residues = [a for a in range(1, period, 2) if a % ell]
    for q in auxiliary_primes(period, ell):
        allowed = allowed_powers(q, ell)
        if q == p:
            if 2 not in allowed:
                return True
            continue
        # A table indexed by a mod q-1. Zero is a possible ell-th power.
        good = bytearray(q - 1)
        value = 1
        for j in range(q - 1):
            good[j] = (value + 2) % q in allowed
            value = value * p % q
        residues = [a for a in residues if good[a % (q - 1)]]
        if not residues:
            return True
    return False


def pure_exponent(value, p):
    """Return k when value = p^k, including k=0, and None otherwise."""
    if value <= 0:
        return None
    k = 0
    while value % p == 0:
        value //= p
        k += 1
    return k if value == 1 else None


def gp_output(executable, commands):
    # GP may recover from a line error, so also check diagnostics and the marker.
    lines = ['default(parisizemax,1500000000);', *commands, 'print("VERIFIED");quit(0);']
    result = subprocess.run([executable, '-fq'], input='\n'.join(lines) + '\n',
                            text=True, capture_output=True, check=True)
    output = result.stdout.splitlines()
    errors = [line for line in result.stderr.splitlines()
              if '***' in line and '***   Warning:' not in line]
    if errors or not output or output[-1] != 'VERIFIED':
        raise RuntimeError(result.stdout[-1000:] + '\n' + result.stderr[-1500:])
    return [ast.literal_eval(line) for line in output[:-1]]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('bound', type=int)
    parser.add_argument('--gp', default='gp')
    args = parser.parse_args()
    if args.bound < 2:
        parser.error('bound must be at least 2')
    primes = [p for p in primes_to(args.bound) if p > 2]
    counts = Counter()
    thue_pairs, gp_commands, candidates = [], [], []

    for p in primes:
        h = class_number(p)
        if h % 2:
            raise ArithmeticError(f'unexpected odd class number for p={p}')
        gp_commands.append(f'if(qfbclassno(-8*{p})!={h},print("CLASS ERROR");quit(2));')
        if p % 8 == 7:
            x, y = pell_point(p)
            if x <= 1 or y <= 0 or x * x - p * y * y != 1:
                raise ArithmeticError(f'invalid Pell certificate for p={p}')
            if y % p:
                counts['pell'] += 1
            else:
                # The first positive Pell point is the only possible midpoint.
                counts['pell_midpoint'] += 1
                a, z = pure_exponent(x - 1, p), math.isqrt(x + 1)
                if a is not None and a >= 3 and a % 2 and z * z == x + 1:
                    candidates.append((p, a, z, 2))
        for ell in odd_prime_factors(h // 2):
            for factor in (60, 840, 2520, 5040, 27720):
                if modular_cover(p, ell, ell * factor):
                    counts[f'period_factor_{factor}'] += 1
                    break
            else:
                thue_pairs.append([p, ell])
                for v in range(1, ell):
                    gp_commands.append(
                        f'print([{p},{ell},{v},thue(thueinit(x^{ell}-{p}^{v},1),2)]);')

    answers = gp_output(args.gp, gp_commands)
    expected = {(p, ell, v) for p, ell in thue_pairs for v in range(1, ell)}
    if len(answers) != len(expected) or {tuple(row[:3]) for row in answers} != expected:
        raise ArithmeticError('missing or repeated Thue equation')
    nonempty = []
    for p, ell, v, solutions in answers:
        if solutions:
            nonempty.append([p, ell, v, solutions])
        for z, w in solutions:
            if z ** ell - p ** v * w ** ell != 2:
                raise ArithmeticError('invalid Thue solution')
            k = pure_exponent(w, p)
            if z > 1 and k is not None:
                a = v + ell * k
                if a >= 3 and a % 2:
                    candidates.append((p, a, z, ell))

    # For larger bounds an integer root can be composite. A certified prime
    # power here gives the original prime bases and both original exponents.
    witnesses = set()
    for p, a, z, factor in candidates:
        if p ** a < 10 ** 6:
            continue
        [answer] = gp_output(args.gp, [f'k=isprimepower({z},&q);print(if(k,[q,k],[0,0]));'])
        r, k = answer
        if k:
            b = factor * k
            if p ** a + 2 != r ** b:
                raise ArithmeticError('invalid prime-power witness')
            witnesses.add((p, a, r, b))
    print(json.dumps(dict(bound=args.bound, odd_lower_primes=len(primes),
                          counts=dict(sorted(counts.items())), thue_pairs=thue_pairs,
                          thue_equations=len(answers), nonempty=nonempty,
                          witnesses=sorted(witnesses)), indent=2))


if __name__ == '__main__':
    main()
