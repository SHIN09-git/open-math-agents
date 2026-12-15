#!/usr/bin/env python3
"""Check the small list of matches and proper divisors, not completeness."""
from math import gcd,isqrt
from pathlib import Path

HERE=Path(__file__).resolve().parent


def require(ok, msg="invalid certificate"):
    if not ok:
        raise ArithmeticError(msg)


def prime(v):
    return v>1 and all(v%p for p in range(2,isqrt(v)+1))


def main():
    candidates = {}
    for row in (HERE/'matches.txt').read_text().splitlines():
        p,a,q,b,r,e,J,m = map(int,row.split())
        require(3<=p<q<r<=3265 and all(map(prime,(p,q,r))))
        require(1<=a<=32 and 1<=b<=20 and 2<=e<2**24)
        require(J==int(f"{p}{a}{q}{b}{r}3") and m==p**a*q**b*r**3-10)
        require(10*J<m<100*J and gcd(m,10*J)==1)
        require((J*pow(10,e+1,m)+1)%m==0)
        require((e,J,m) not in candidates)
        candidates[e,J,m]=(p,a,q,b,r)
    print("verified width matches:",len(candidates))
    require(len(candidates)==63)
    for row in (HERE/'factors.txt').read_text().splitlines():
        e,J,m,v = map(int,row.split())
        require(10<e and 1<v<2**32)
        require((J*pow(10,e+1,m*v)+1)%(m*v)==0)
        candidates.pop((e,J,m))
    require([z[0] for z in sorted(candidates)]==[6562317,10054205,10691330,16600553])
    print("verified proper divisors:",63-len(candidates))
    print("remaining e J m p a q b r")
    for key,data in sorted(candidates.items()):
        print(*key,*data)


if __name__=='__main__':
    main()
