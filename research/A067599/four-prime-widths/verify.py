#!/usr/bin/env python3
"""Four-prime width verifier. Python 3.10+, standard library only."""
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent


def require(ok, msg="certificate failure"):
    if not ok:
        raise ArithmeticError(msg)


def primes_to(n):
    return [v for v in range(2,n+1)
            if all(v%p for p in range(2,isqrt(v)+1))]


def prefixes():
    """Regenerate the necessary domain from the four-prime inequalities."""
    primes = [p for p in primes_to(220) if p not in (2,5)]
    def choices(p,limit):
        return [(i,p**i) for i in range(1,limit+1)
                if p**i < 10**6 * 10**(len(str(p))+len(str(i)))]
    first = {p:choices(p,32) for p in primes}
    second = {p:choices(p,20) for p in primes}
    for p,q,r in combinations(primes,3):
        for c in range(4,8):
            if r**(c-1) * 3 >= 32 * 10**6:
                continue
            for b,y in second[q]:
                v = y * r**c
                for a,x in first[p]:
                    m = x*v-10
                    J = int(f"{p}{a}{q}{b}{r}{c}")
                    if 10*J < m < 100*J and gcd(10*J,m)==1:
                        yield (p,a,q,b,r,c), (J,m)


def divisors(n):
    # Distinct prime divisors, for exact orders in W records.
    d = 2
    while d*d <= n:
        if n%d==0:
            yield d
            while n%d==0:
                n //= d
        d = 3 if d==2 else d+2
    if n > 1:
        yield n


def check(J,m,kind,proof):
    z = -pow(10*J,-1,m) % m
    if kind == 'P':
        u,d = proof
        require(u>1 and m%u==0 and d>0)
        require(pow(10,d,u)==1 and pow(z,d,u)!=1)
    elif kind == 'C':
        u,d,v,f,w = proof
        require(u>1 and v>1 and m%u==0 and m%v==0)
        require(0<w<=100000 and d>0 and f>0 and d%w==f%w==0)
        require(pow(10,d,u)==1 and pow(10,f,v)==1)
        A, B = pow(z,d//w,u), pow(z,f//w,v)
        for i in range(w):
            require(pow(10,i*(d//w),u)!=A or pow(10,i*(f//w),v)!=B)
    elif kind == 'W':
        e,d = proof
        require(10 < e < d <= m)
        require(pow(10,e,m)==z and pow(10,d,m)==1)
        for p in divisors(d):
            require(pow(10,d//p,m)!=1)
        return e,d
    else:
        raise ArithmeticError("unrecognized certificate")
    return None


def progression_cover(J,m,e,d):
    # A common divisor, or a pair split over even and odd multiples.
    def fixed(x,D):
        for p in primes_to(200):
            if ((J*pow(10,x+1,m*p)+1)%(m*p)==0 and
                    pow(10,D,m*p)==1):
                return p
        return None
    a = fixed(e,d)
    if a:
        return a,
    a,b = fixed(e,2*d),fixed(e+d,2*d)
    if a and b:
        return a,b
    return ()


def scan():
    expected = dict(prefixes())
    stats = defaultdict(Counter)
    first = defaultdict(list)
    survivors = []
    for row in (HERE/'widths.txt').read_text().splitlines():
        f = row.split()
        key = tuple(map(int,f[:6]))
        J,m = expected.pop(key)
        k,c = f[6],key[-1]
        stats[c][k] += 1
        ans = check(J,m,k,tuple(map(int,f[7:])))
        if ans is None:
            continue
        e,d = ans
        first[c].append((e,d,J,m))
        cover = progression_cover(J,m,e,d)
        if cover:
            stats[c]['fixed'+str(len(cover))] += 1
        else:
            stats[c]['left'] += 1
            survivors.append((key,J,m,e,d))
    require(not expected, "missing prefixes")
    for c in (4,5,6,7):
        counts = [stats[c][k] for k in ('P','C','W','fixed1','fixed2','left')]
        print("c =",c,"P C W fixed1 fixed2 left:",*counts)
    print("surviving prefix classes:",len(survivors))
    return first,survivors

def main():
    bounds = {4:8981919, 5:199409526, 6:317789984}
    first,survivors = scan()
    require(len(survivors)==221 and set(first)==set(bounds))
    supplied = {}
    for row in (HERE/'factors.txt').read_text().splitlines():
        c,t,J,m,u = map(int,row.split())
        require((c,t,J,m) not in supplied and 1<u<2**32 and t>10)
        require((J*pow(10,t+1,m*u)+1)%(m*u)==0)
        supplied[c,t,J,m] = u
    for c in (4,5,6):
        n = 0
        for e,d,J,m in first[c]:
            for t in range(e,bounds[c],d):
                supplied.pop((c,t,J,m))
                n += 1
        on_edge = [(J,m) for key,J,m,e,d in survivors
                   if key[-1]==c and bounds[c]>=e and (bounds[c]-e)%d==0]
        require(len(on_edge)==1)
        print("c =",c,"excluded widths with multiplicity:",n,
              "next width:",bounds[c],"prefix and modulus:",*on_edge[0])
    require(not supplied)
    for key,J,m,e,d in survivors:
        if key[-1]==6:
            exclusions = {3172116: ((0,13),(2,7)),
                          31112136: ((0,13),)}[J]
            for k,p in exclusions:
                require(pow(10,3*d,m*p)==1)
                require((J*pow(10,e+k*d+1,m*p)+1)%(m*p)==0)
            print("remaining c=6:",*key,"J m e period:",J,m,e,d)


if __name__ == '__main__':
    main()
