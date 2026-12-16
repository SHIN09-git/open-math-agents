"""Finite identity diagnostics for proof.md; not a proof by computation."""
from collections import Counter
from fractions import Fraction as F
from math import gcd, lcm, prod
from itertools import combinations, product


def fac(n):
    pairs = []
    p = 2
    while p*p <= n:
        a = 0
        while not n % p:
            a += 1
            n //= p
        if a:
            pairs.append((p, a))
        p += 1
    if n > 1:
        pairs.append((n, 1))
    return pairs


def divs(n):
    out = [1]
    for p, a in fac(n):
        out = [v*p**j for v in out for j in range(a+1)]
    return sorted(out)


def digits(x, b):
    out = []
    while x:
        x, d = divmod(x, b)
        out.append(d)
    return out[::-1]


def value(ds, b):
    n = 0
    for d in ds:
        n = n*b + d
    return n


def code(f, b):
    return [d for block in f for v in block for d in digits(v, b)]


def ordinary():
    hits, longest = Counter(), Counter()
    for n in range(2, 50_001):
        f = fac(n)
        for b in range(2, 13):
            ds = code(f, b)
            if value(ds, b) != n:
                continue
            k = len(f)
            assert all(p**(a-1) < a*b**(2*k) for p, a in f)
            i = max(j for j, (_, a) in enumerate(f) if a > 1)
            t = k-1-i
            hits[b] += 1
            longest[b] = max(longest[b], t)
            if t:
                assert n % b == 1
                e = value(code(f[:-1], b), b)
                p = f[-1][0]
                assert (n//p-b)*p == e*b**(len(digits(p, b))+1)+1
    print("n=2..50000; (base, fixed points, max singleton tail or -):")
    print([(b, hits[b], longest.get(b, "-")) for b in range(2, 13)])


def planted():
    # Choose q,r,m first and solve the two-prime equation for C;
    # C need not have the digits of an actual prefix.
    count = 0
    primes = [x for x in range(3, 70) if fac(x) == [(x, 1)]]
    for b, m in product(range(2, 13), (13, 29, 101, 223)):
        if gcd(m, b) != 1:
            continue
        for q, r in combinations(primes, 2):
            L, M = len(digits(q, b)), len(digits(r, b))
            B = b**(M+2)
            C = m*q*r-B*q-b*r
            if C <= 0:
                continue
            N = m*C+b*B
            d = m*q-b
            assert N == d*(m*r-B)
            assert m*b**L <= d*b*(b+1) and d < m*b**L
            assert gcd(d, m) == 1 and d % m == -b % m
            assert ((d+b)//m, (N//d+B)//m) == (q, r)
            count += 1
    # Check the polynomial expansion against literal digit concatenation.
    polynomials = 0
    for b in range(2, 13):
        for p, q, r in combinations((3, 5, 7, 11, 13, 17, 19, 23), 3):
            m0, e0 = 4, value(code([(2, 2)], b), b)
            P, Q, R = [b**len(digits(x, b)) for x in (p, q, r)]
            C = ((e0*P+p)*b+1)*Q*R*b*b + b*R + 1
            B = b*b*R
            enc = value(code([(2, 2), (p, 1), (q, 1), (r, 1)], b), b)
            assert enc == C+B*q+b*r
            E = m0*b**3*Q*R
            G = m0*((e0*P*b+1)*Q*R*b*b+b*R+1)
            assert m0*p*C+b*B == E*p*p+G*p+b**3*R
            polynomials += 1
    print("planted positive divisor identities:", count)
    print("three-prime literal suffix expansions:", polynomials)


def packing():
    pairs = Counter()
    equal_singleton = 0
    for N in range(2, 8001):
        ds = divs(N)
        powers = [(p, p**j) for p, a in fac(N) for j in range(1, a+1)]
        for m in range(1, 15):
            if m**4 == N:
                equal_singleton += 1
                assert [d for d in ds if gcd(d, m) == 1] == [1]
            classes = {}
            for d in ds:
                if gcd(d, m) == 1:
                    classes.setdefault(d % m, []).append(d)
            for cl in classes.values():
                for d, e in combinations(cl, 2):
                    if e >= 2*d or (e-d)**4*N >= d**4*m**4:
                        continue
                    g = gcd(d, e)
                    assert not ((e-d)//m) % g
                    # exp(total logarithmic weight of differing signs).
                    weight = prod(p for p, h in powers if (d % h == 0) != (e % h == 0))
                    assert weight*g*g == d*e and weight**2 > N
                    pairs["below" if m**4 < N else "above"] += 1
    assert pairs["below"] and pairs["above"] and equal_singleton
    print("local unit pairs (below, above), equality moduli:",
          pairs["below"], pairs["above"], equal_singleton)


def inversion():
    tests = roots = repeated = zero_lead = 0
    for p, cap in ((2, 8), (3, 5), (5, 3), (7, 3), (11, 2)):
        for j in range(1, cap+1):
            mod, small = p**j, p**((j+1)//2)
            for A, B, C in product(range(-4, 5), range(-4, 5), range(1, 7)):
                if C % p == 0:
                    continue
                tests += 1
                xs = [x for x in range(mod) if (A*x*x+B*x+C) % mod == 0]
                if not xs:
                    continue
                roots += len(xs)
                repeated += B*B == 4*A*C
                zero_lead += A == 0
                z0 = pow(xs[0], -1, mod)
                allowed = {z0 % small, (-z0-B*pow(C, -1, mod)) % small}
                assert all(pow(x, -1, small) in allowed for x in xs)
                assert len({x % small for x in xs}) <= 2
    assert repeated and zero_lead
    print("quadratics, roots, nonempty repeated-root / linear cases:",
          tests, roots, repeated, zero_lead)


def sieve_weights():
    checks = 0
    for d, Z in product((1, 2, 6, 30, 49, 70, 105, 125, 385), (3, 9, 27, 64)):
        S = [r for r in range(1, Z+1)
             if gcd(r, d) == 1 and all(a == 1 for _, a in fac(r))]
        phi = lambda r: prod(p-1 for p, _ in fac(r))  # squarefree r only
        mu = lambda r: (-1)**len(fac(r))            # squarefree r only
        G = sum(F(1, phi(r)) for r in S)
        y = {r: F(mu(r), phi(r))/G for r in S}
        w = {r: r*sum(mu(l//r)*y[l] for l in S if l % r == 0) for r in S}
        assert w[1] == 1 and all(abs(w[r]) <= r for r in S)
        assert all(sum(w[r]/r for r in S if r % l == 0) == y[l] for l in S)
        assert sum(w[r]*w[s]/lcm(r, s) for r in S for s in S) == 1/G
        h = sum(F(1, n) for n in range(1, Z+1))
        hn = sum(F(1, n) for n in range(1, Z+1) if gcd(n, d) == 1)
        assert G >= hn >= h*prod(F(p-1, p) for p, _ in fac(d))
        checks += 1
    print("exact rational sieve tests:", checks)


def gaps():
    tests = 0
    for t in range(3, 8):
        from itertools import combinations_with_replacement
        for lengths in combinations_with_replacement(range(1, 11), t):
            J = sum(lengths)
            L, M = lengths[-2:]
            if t == 3:
                z = lengths[0]
                assert J-3*z == L-z+M-z >= 0
            else:
                u = t*(L+M)-2*J
                assert u == 2*sum(L-z for z in lengths[:-2])+(t-2)*(M-L) >= 0
                assert sum(lengths[:-2])*t == (t-2)*J-u
                assert M-lengths[0] <= 2*u
            tests += 1
    print("length gap identities:", tests)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O")
    ordinary()
    planted()
    packing()
    inversion()
    sieve_weights()
    gaps()
