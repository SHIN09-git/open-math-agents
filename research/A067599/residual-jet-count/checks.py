"""Local algebra diagnostics only; the graph examples have lines and
are NOT being used to test the no-polynomial-map hypothesis.
"""
from collections import Counter
from fractions import Fraction
from math import comb, factorial, prod
from random import Random
import json

rng = Random(723176)
counts = Counter()


def basis(d, J):
    return [(i,j,k,l) for i in range(min(d, J+1)) for j in range(J-i+1)
            for k in range(J-i-j+1) for l in range(J-i-j-k+1)]


def s(d, J):
    return comb(J+4,4) - (comb(J-d+4,4) if J >= d else 0)


def weight(n):
    # Number of monomials up to degree q-1 is q*(q+1)/2.
    lo, hi = 0, n+1
    while hi - lo > 1:
        q = (lo+hi)//2
        if q*(q+1)//2 <= n:
            lo = q
        else:
            hi = q
    return lo*(lo-1)*(lo+1)//3 + lo*(n-lo*(lo+1)//2)


def det(A):
    # Fraction-free elimination.
    A = [r[:] for r in A]
    prev, sign = 1, 1
    for i in range(len(A)-1):
        k = next((k for k in range(i,len(A)) if A[k][i]), None)
        if k is None:
            return 0
        if i != k:
            A[i], A[k] = A[k], A[i]
            sign *= -1
        pivot = A[i][i]
        for j in range(i+1, len(A)):
            for k in range(i+1, len(A)):
                x = pivot*A[j][k]-A[j][i]*A[i][k]
                assert x % prev == 0
                A[j][k] = x//prev
            A[j][i] = 0
        prev = pivot
    return sign*A[-1][-1]


def partial(a, k, x):
    if k > a:
        return 0
    return factorial(a)//factorial(a-k) * x**(a-k)


for d, J, e in [(2,2,4), (2,3,5), (3,3,5), (3,4,6)]:
    # z=x^d, w=y^e. Monomials modulo x^d-z with x exponent < d
    # restrict to x^a y^b with pairwise distinct exponent vectors.
    terms = sorted(((i+d*k, j+e*l) for i,j,k,l in basis(d,J)), key=sum)
    n = s(d,J)
    assert e > J and len(terms) == len(set(terms)) == n
    assert max(map(sum, terms)) <= n-1
    for x, y in [(0,0),(1,-1),(9,3)]:
        mat = [[partial(a,u,x)*partial(b,v,y) for a,b in terms] for u,v in terms]
        assert all(mat[i][j] == 0 for i in range(n) for j in range(i))
        W = prod(mat[i][i] for i in range(n))
        assert W == prod(factorial(i)*factorial(j) for i,j in terms)
        assert W % 101
        counts["full_jet_determinants"] += 1
    if n > 40:
        continue
    for p in (5,7,11,13,17):
        x0, y0 = rng.randrange(p), rng.randrange(p)
        for _ in range(2):
            pts = [(x0+p*rng.randrange(100), y0+p*rng.randrange(100)) for _ in terms]
            A = [[x**a * y**b for a,b in terms] for x,y in pts]
            value = det(A)
            assert value % p**weight(n) == 0
            if value:
                counts["nonzero_determinants"] += 1
            counts["valuation_tests"] += 1

for p in (5,11,17,31):
    for n in range(1,16):
        # A=product(y-j*x-p*c_j) cuts n mutually distinct rational
        # curves in the graph and they all meet the zero class.
        f = {(0,0):1}
        for j in range(n):
            g = Counter()
            for (u,v), a in f.items():
                g[u,v+1] += a
                g[u+1,v] -= j*a
                g[u,v] -= p*(j+1)*a
            f = g
        assert min(u+v for (u,v),a in f.items() if a%p) == n
        if p > n:
            assert f[0,n]*factorial(n) % p
        counts["class_orders"] += 1

for n in range(1,120):
    degrees = [j for j in range(n) for _ in range(j+1)]
    assert sum(degrees[:n]) == weight(n)
for d in range(2,11):
    for D in range(1,101):
        # Multiplication by an auxiliary gives this many independent
        # classes in the larger space.
        assert s(d,2*D) <= 16*s(d,D)
        counts["rank_deficits"] += 1

sample = {}
for den in (10, 100, 1000, 10000):
    J = 7
    while weight(s(6,J)) <= den*(J+1)*s(6,J):
        J *= 2
    sample[f"1/{den}"] = {"J":J,"s":s(6,J),"L":weight(s(6,J))}
assert 3*Fraction(19,100)+Fraction(1,3) < 1
assert 5*Fraction(19,100) < 1
print(json.dumps(dict(checks=counts, sextic_sufficient_orders=sample),
                 indent=2, sort_keys=True))
