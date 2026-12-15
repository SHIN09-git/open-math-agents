#!/usr/bin/env python3
"""Optional regeneration of widths.txt; verifier does not import SymPy."""
import math
from itertools import combinations


from sympy import factorint, n_order


def prefix_rows():
    # Ordering used for the file; the checker identifies each prefix by
    # its six fields, and separately enumerates the required set.
    primes = [x for x in range(3,221,2) if x!=5 and
              all(x%p for p in range(2,math.isqrt(x)+1))]
    blocks = {v:[(i,v**i,int(f"{v}{i}"),10**len(f"{v}{i}"))
                 for i in range(1,33)
                 if v**i < 10**6 * 10**len(f"{v}{i}")] for v in primes}
    for p,q,r in combinations(primes,3):
        for c,z,C,T in blocks[r]:
            if not 4<=c<=7:
                continue
            for b,y,B,S in blocks[q]:
                if b>20:
                    continue
                for a,x,A,_ in blocks[p]:
                    m = x*y*z-10
                    J = (A*S+B)*T+C
                    if 10*J<m<100*J and math.gcd(m,10*J)==1:
                        yield p,a,q,b,r,c,m,J


def base_order_dlog(m, x, y, d):
    # Require x^d == 1. Baby-step giant-step in the cyclic subgroup.
    h = math.isqrt(d)+1
    a, baby = 1, {}
    for j in range(h):
        baby[a] = j
        a = a*x % m
    inv = pow(a,-1,m)
    v = y
    for i in range(h):
        if v in baby:
            e = (h*i+baby[v]) % d
            if pow(x,e,m) == y:
                return e
        v = v*inv % m
    return None


def global_log(m,z,d):
    # Solve the discrete logarithm on primary components of the ORDER.
    total = 0
    for prime,k in sorted(factorint(d).items()):
        u = int(prime**k)
        g = d//u
        y = base_order_dlog(m,pow(10,g,m),pow(z,g,m),u)
        if y is None:
            raise ArithmeticError("no global logarithm")
        total += y*g*pow(g,-1,u)
    e = total % d
    if pow(10,e,m) != z:
        raise ArithmeticError("invalid global logarithm")
    return e


def certificate(m,J):
    z = -pow(10*J,-1,m) % m
    groups = []
    for p,k in sorted(factorint(m).items()):
        u = int(p**k)
        d = int(n_order(10,u))
        if pow(z,d,u) != 1:
            return 'P',u,d
        groups.append((u,d))

    for (u,d),(v,f) in combinations(groups,2):
        w = math.gcd(d,f)
        if w == 1:
            continue
        a = base_order_dlog(u,pow(10,d//w,u),pow(z,d//w,u),w)
        b = base_order_dlog(v,pow(10,f//w,v),pow(z,f//w,v),w)
        if a is None or b is None:
            raise ArithmeticError("missing local logarithm")
        if a != b:
            return 'C',u,d,v,f,w

    D = math.lcm(*(d for u,d in groups))
    E = global_log(m,z,D)
    return 'W',E,D


def output():
    for prefix in prefix_rows():
        m,J = prefix[-2:]
        record = certificate(m,J)
        print(*prefix[:6],*record,flush=True)


if __name__=='__main__':
    output()
