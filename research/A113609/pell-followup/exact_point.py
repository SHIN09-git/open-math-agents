"""Rebuild exact fundamental (x,y) in batches, even for million-digit units.
Usage: python exact_point.py D [D ...]   (requires gmpy2)
"""
import argparse
from array import array
import json
from math import isqrt
import gmpy2 as g
from check_table import factor


def fundamental(d):
    if d <= 0 or d % 4 != 3:
        raise ValueError("expected a positive D congruent to 3 mod 4")
    root = isqrt(d)
    coeff = array("I")
    m, v, a = 0, 1, root
    while True:
        coeff.append(a)
        m = v*a-m
        v = (d-m*m)//v
        a = (root+m)//v
        if a == 2*root:
            break
    assert len(coeff) % 2 == 0

    def matrix(lo, hi):
        if hi-lo <= 96:
            x, u, y, v = 1, 0, 0, 1
            for k in range(lo, hi):
                a = coeff[k]
                x, u, y, v = a*x+u, x, a*y+v, y
            return tuple(map(g.mpz, (x,u,y,v)))
        mid = (lo+hi)//2
        a,b,c,e = matrix(lo,mid)
        f,h,i,j = matrix(mid,hi)
        return a*f+b*i,a*h+b*j,c*f+e*i,c*h+e*j

    x, _, y, _ = matrix(0,len(coeff))
    assert x > 1 and y > 0 and x*x-d*y*y == 1
    return x, y, len(coeff)


def neighbor_check(n, known, primorial, trial_limit):
    """One proven prime divisor with a nontrivial coprime remainder suffices."""
    common = g.gcd(n, primorial)
    small = []
    k = 2
    while k*k <= common and k <= trial_limit:
        if common % k == 0:
            small.append(k)
            common //= k
        k = 3 if k == 2 else k+2
    if common > 1:
        small.append(int(common))
    primes = sorted(set(small + [p for p in known if n % p == 0]))
    assert all(factor(p) == [p] for p in primes)
    for p in primes:
        rest, e = g.remove(n,p)
        if rest > 1:
            assert rest % p != 0
            return {"prime_power": False,"divisors":primes,
                    "valuation_at_first":int(e),"remainder_greater_than_one":True}
        if rest == 1:
            return {"prime_power":True,"base":p,"exponent":int(e)}
    return {"prime_power":None,"divisors":[]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("D",type=int,nargs="+")
    parser.add_argument("--trial-limit",type=int,default=1000000)
    args = parser.parse_args()
    product = g.primorial(args.trial_limit)
    for d in args.D:
        x,y,period = fundamental(d)
        primes = factor(d)
        answer = {
            "D":d, "factors":primes, "period":period,
            "x_decimal_digits":len(x.digits(10)), "y_decimal_digits":len(y.digits(10)),
            "exact_norm":1, "odd_y":bool(y%2), "gcd_y_D":int(g.gcd(y,d)),
            "y_mod_2D":int(y%(2*d)),
            "x_minus_1":neighbor_check(x-1,primes,product,args.trial_limit),
            "x_plus_1":neighbor_check(x+1,primes,product,args.trial_limit),
        }
        if x.bit_length() < 100:
            answer.update(x=int(x),y=int(y))
        print(json.dumps(answer),flush=True)


if __name__ == "__main__":
    main()
