"""Verify all large penultimate widths at exactly 24 digits without a giant sieve.

Uses only integer arithmetic and the standard library. The supplied factors
are untrusted inputs: products and primality are checked recursively.
"""
import json
from pathlib import Path
from math import gcd,isqrt,prod
from itertools import combinations,product
from collections import Counter
from functools import lru_cache

FILE=Path(__file__).resolve().with_name('certificate.json')
cert=json.loads(FILE.read_text('ascii'))
used=set()


def require(test,msg):
    if not test:
        raise ValueError(msg)


@lru_cache(None)
def check_prime(p):
    require(type(p) is int and p>=2,'prime input')
    if p<=1000:
        require(all(p%i for i in range(2,isqrt(p)+1)),'small prime')
        return
    used.add(str(p))
    a,factors=cert['pratt'][str(p)]
    require(1<a<p and prod(factors)==p-1,'Lucas data')
    require(pow(a,p-1,p)==1,'Fermat relation')
    for q in set(factors):
        require(2<=q<p,'recursion')
        check_prime(q)
        require(gcd(pow(a,(p-1)//q,p)-1,p)==1,'full order')


def divisors(factors):
    powers=[[p**i for i in range(n+1)] for p,n in Counter(factors).items()]
    for choice in product(*powers):
        yield prod(choice)


def run():
    prefix_codes=set()
    rows=[]
    for length in (1,2):
        h=11-length
        for primes in combinations((3,7),length):
            for exps in product(range(1,10),repeat=length):
                m=prod(p**a for p,a in zip(primes,exps))
                e=int(''.join(f'{p}{a}' for p,a in zip(primes,exps)))
                if not 100*(e+1)<m<10000*(e+1):
                    continue
                prefix_codes.add(str(e))
                C=int(str(e)+'0'*h+'1'+'0'*h+'1')
                B=10**(h+2)
                target=m*C+10*B
                factors=cert['large'][str(e)]
                require(prod(factors)==target,'wrong product')
                for p in factors:check_prime(p)
                tries=divisible=0
                for v in divisors(factors):
                    tries+=1
                    if (v+10)%m:continue
                    q=(v+10)//m
                    if not 10**(h-1)<=q<10**h:continue
                    divisible+=1
                    if (target//v+B)%m:continue
                    s=(target//v+B)//m
                    require(not q<s<10**h,'unexpected ordered integer root')
                rows.append(dict(h=h,m=m,e=e,divisors=tries,eligible=divisible))
    require(set(cert['large'])==prefix_codes and set(cert['pratt'])==used,'unused/missing certificates')
    print(json.dumps(dict(prefixes=len(rows),verified_nodes=len(used),
                          tested_divisors=sum(r['divisors'] for r in rows),
                          matching_divisors=sum(r['eligible'] for r in rows),
                          integer_roots=0,coverage=rows),indent=2,sort_keys=True))


if __name__=='__main__':
    run()
