#!/usr/bin/env python3
"""Verified compositeness covers for A067599 R2.H1.

Requires Python 3.10+ and NumPy. No network or precomputed prime tables.
"""
import hashlib
from math import gcd, isqrt, lcm
from pathlib import Path

import numpy as np


def require(ok, message="verification failed"):
    if not ok:
        raise ArithmeticError(message)


def factors():
    table = {}
    for row in Path(__file__).with_name('factors.txt').read_text().splitlines():
        t, d = map(int, row.split())
        require(0 <= t <= 64 and t not in table)
        require(1 < d < 2**32 and gcd(d, 83339) == 1)
        require((35730*pow(10,12460+83338*t,d)+1) % d == 0)
        table[t] = d
    missing = sorted(set(range(65)) - table.keys())
    require(missing == [3,4,5,10,39,42,46])
    return table


def smallest_factors(B):
    a = list(range(B+1))
    for q in range(2, isqrt(B)+1):
        if a[q] == q:
            for j in range(q*q, B+1, q):
                if a[j] == j:
                    a[j] = q
    return a


def make(B, M):
    """Propose progressions; the divisibility checks below do not rely on
    completeness, minimal period, or primality of the proposed divisor p.
    """
    spf = smallest_factors(B)
    for p in range(7, B+1):
        if spf[p] != p or p in (397,83339):
            continue
        b = pow(10,83338,p)
        a = 35730*pow(10,12460,p) % p
        s = m = p-1
        while s > 1:
            q = spf[s]
            while s%q == 0:
                s //= q
            while m%q == 0 and pow(b,m//q,p) == 1:
                m //= q
        g = gcd(m,M)
        h = m//g
        if spf[h] != h:
            continue
        c = -pow(a,-1,p) % p
        if pow(c,m,p) != 1:
            continue
        L = isqrt(m)+1
        baby = {}
        x = 1
        for j in range(L):
            baby[x] = j
            x = x*b % p
        step = pow(x,-1,p)
        x = c
        for i in range(L):
            if x in baby:
                t = (i*L+baby[x]) % m
                break
            x = x*step % p
        else:
            raise ArithmeticError("failed discrete logarithm")
        require(1 < p < 2**32 and gcd(p,83339)==1)
        require(0 <= t < m and pow(10,83338*m,p)==1)
        require((35730*pow(10,12460+83338*t,p)+1) % p == 0)
        yield p,m,t


def prime(h):
    return h >= 2 and all(h%d for d in range(2, isqrt(h)+1))


def density(rows,M):
    """Return numerator & denominator of an upper bound for survivors."""
    S = 10**9
    w = np.full(M,S,dtype=np.uint64)
    by = {}
    for p,m,t in rows:
        g = gcd(m,M)
        h = m//g
        if h == 1:
            w[t::m] = 0
        else:
            by.setdefault(h,[]).append((g,t))
    require(len(rows) < S and M < S and S*S < 2**64)
    base = M - int(np.count_nonzero(w))
    singles = {}
    for h,items in sorted(by.items()):
        require(prime(h) and h < S)
        if len(items) == 1:
            g,t = items[0]
            z = singles.get((g,t%g),S)
            singles[g,t%g] = z-z//h
            continue
        # The next digit of t in base h, beyond the digits visible mod M.
        dh = 1
        while M%(dh*h) == 0:
            dh *= h
        L = lcm(*(g for g,t in items))
        require(M%L == 0)
        u = np.zeros(L,dtype=np.uint64)
        digit = {}
        for g,t in items:
            require(g%dh == 0)
            digit.setdefault((t//dh)%h,[]).append((g,t%g))
        for congruences in digit.values():
            if len(congruences)==1:
                g,r = congruences[0]
                u[r::g] += 1
            else:
                seen = np.zeros(L,dtype=np.bool_)
                for g,r in congruences:
                    seen[r::g] = True
                u += seen
        require(int(u.max()) <= h)
        a = w.reshape(-1,L)
        if 32*int(u.sum()) < L:
            for r in np.nonzero(u)[0]:
                b = a[:,r]
                b -= b*int(u[r])//h
        else:
            a -= a*u//h
    for (g,r),z in singles.items():
        a = w[r::g]
        a -= a*(S-z)//S
    return sum(map(int,w)), M*S, base, len(by)


def selftest():
    # Synthetic progression unions with repeated digits, overlap and
    # prime powers shared with the base modulus. This checks the density
    # arithmetic, not the discovery of the prime divisors.
    M = 12
    for pairs in (
        [(8,1),(24,1),(24,5),(24,13),(9,2),(18,11),(60,17),(60,41)],
        [(8,3),(9,1),(5,4),(7,6),(11,2),(6,0),(7,3)],
        [(2,0),(4,1),(20,3),(28,3),(44,3),(52,3)],
    ):
        n,d,_,_ = density([(0,m,t) for m,t in pairs],M)
        period = lcm(M,*(m for m,_ in pairs))
        good = sum(all(i%m != t for m,t in pairs) for i in range(period))
        require(good*d <= n*period <= good*d + 2*M*len(pairs)*period)


def main():
    selftest()
    require((35730*pow(10,12460,83339)+1)%83339 == 0)
    require(pow(10,83338,83339) == 1)
    print("verified proper divisors 0..64:",len(factors()),flush=True)
    B, M = 2000000, 720720
    rows = list(make(B,M))
    digest = hashlib.sha256()
    for p,m,t in rows:
        digest.update(f"{p} {m} {t}\n".encode('ascii'))
    print("divisor bound, base modulus:",B,M)
    print("progressions:",len(rows))
    print("sha256 of divisor,period,residue rows:",digest.hexdigest(), flush=True)
    n,d,base,groups = density(rows,M)
    print("covered modulo base alone:",base)
    print("extra prime digits:",groups)
    require(10000*(d-n) > 7535*d)
    print(f"covered density >= {d-n}/{d} > 0.7535")


if __name__ == '__main__':
    main()
