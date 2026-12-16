"""Identity checks for two-direction count. Not an asymptotic proof."""
from collections import Counter
from itertools import combinations
from math import gcd, isqrt, prod


def length(x, b):
    k = 0
    while x:
        x //= b
        k += 1
    return k


def singleton(us, b):
    e, w = 0, 0
    for p in us:
        L = length(p, b)
        e, w = b*(e*b**L+p)+1, w+L+1
    return e, w


def approximate(a, M, Q):
    # q*a == r (mod M), with signed remainder as in section 5.
    for q in range(1, Q+1):
        r = q*a % M
        if 2*r > M:
            r -= M
        if abs(r)*(Q+1) <= M:
            return q, r
    raise ArithmeticError("missing approximation")


def circular():
    ties = exact = cases = 0
    for M in range(1, 70):
        for a in range(M):
            for Q in range(1, 50):
                q, r = approximate(a, M, Q)
                assert 1 <= q <= Q and not (q*a-r) % M
                ties += abs(r)*(Q+1) == M
                exact += r == 0
                cases += 1
    assert ties and exact
    print("rational approximations, ties, exact:", cases, ties, exact)


def primes(n):
    return [p for p in range(2, n+1) if all(p % d for d in range(2, isqrt(p)+1))]


def reverse():
    # Allow arbitrary prefixes while insisting on an actual singleton
    # suffix and all size conditions. These need NOT be fixed points.
    vals = Counter()
    ns = primes(179)
    for b in range(2, 14):
        for p in ns:
            if p <= b:
                continue
            L = length(p, b)
            P = b**L
            for t in range(3):
                for tail in combinations([x for x in ns if x > p], t):
                    u = prod(tail)
                    e, w = singleton(tail, b)
                    s, R = w+1, b**w+e
                    G, M = b**s, P*b**s
                    theta, phi = G*pow(u, -1, M) % M, R*pow(u, -1, M) % M
                    assert gcd(phi, M) == 1
                    # Unique residue class for m given p.
                    m = (theta+phi*pow(p, -1, M)) % M
                    n = m*p*u
                    assert n % M == p*G+R
                    D = length(n, b)
                    Y = b**D
                    if not D >= L+s or not D-2*L < 2*s <= D+2 or m*m > Y:
                        continue
                    assert u*G <= Y <= P*P*u*G and Y < (b*P*u)**2
                    Q = isqrt(P*P*u*G//Y)
                    q, r = approximate(theta, M, Q)
                    N = p*(q*m-r)
                    assert 0 < q < M and N != 0
                    assert N % M == q*phi % M != 0
                    assert (N//p+r) % q == 0 and (N//p+r)//q == m
                    assert N*N*u*G <= 4*M*M*Y
                    vals["cases"] += 1
                    vals["negative"] += N < 0
                    vals["h_le_1"] += Y <= u*G
                    vals["h_eq_p_scale"] += Y == P*P*u*G
                    vals["cross_exact"] += 2*s == D+2
                    vals[f"tail_{t}"] += 1
    print("reverse relaxed cases:", sorted(vals.items()))
    assert vals["negative"] and vals["tail_0"] and vals["tail_1"] and vals["tail_2"]


def band():
    # Check both the unweighted width incidence identity and the
    # narrow length interval after distinguishing one prime.
    totals = Counter()
    for b in range(2, 9):
        widths = [length(p, b)+1 for p in primes(31)]
        for h in range(len(widths)+1):
            for chosen in combinations(widths, h):
                w = sum(chosen)
                for L in range(1, min([x-1 for x in chosen], default=6)+1):
                    # All D satisfying D/2-L < 1+w <= D/2+1.
                    for D in range(max(1, 2*w), 2*(w+L+1)):
                        assert D-2*L < 2*(1+w) <= D+2
                        totals["tuples"] += 1
                        if 8*L >= D:
                            continue
                        assert 4*w >= D
                        totals["narrow"] += 1
                        for d in chosen:
                            rem = w-d
                            assert D-2*L-2-2*rem < 2*d <= D-2*rem
                            totals["incidences"] += 1
    print("bands:", sorted(totals.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O")
    circular()
    reverse()
    band()
