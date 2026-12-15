#!/usr/bin/env python3
"""Finite arithmetic stress tests, not a proof of the counting bound."""
from bisect import bisect_left
from collections import Counter
from math import isqrt


def require(ok):
    if not ok:
        raise ArithmeticError("check failed")


def length(x,b):
    d=0
    while x:
        d+=1
        x//=b
    return d


def prefix(m,b):
    e=w=0
    largest=1
    rest=m
    for p in range(2,m+1):
        if rest%p:
            continue
        largest=p
        a=0
        while rest%p==0:
            a+=1
            rest//=p
        for x in (p,a):
            d=length(x,b)
            e=e*b**d+x
            w+=d
    require(rest==1 and w==length(e,b))
    return e,w,largest


def prime_list(bound):
    return [p for p in range(2,bound)
            if all(p%j for j in range(2,isqrt(p)+1))]


def approx(m,G,Q):
    # Return signed error in units of 1/m. Test the exact 1/(Q+1) boundary.
    if m==1:
        return 1,G,0
    for q in range(1,min(Q,m)+1):
        r=(2*q*G+m)//(2*m)
        delta=q*G-m*r
        if abs(delta)*(Q+1)<=m:
            return q,r,delta
    raise ArithmeticError("missing rational approximation")


def test():
    stats=Counter()
    for m in range(1,67):
        for G in range(1,2*m+1):
            for Q in range(1,33):
                q,r,delta=approx(m,G,Q)
                require(1<=q<=Q and r>=0 and abs(delta)*(Q+1)<=m)
                stats["approximation_samples"]+=1
                stats["equality_at_error_bound"]+=int(abs(delta)*(Q+1)==m)
    primes=prime_list(5**5)
    # Relax the requirement that the suffix is a genuine concatenation.
    # Check the stronger local assertion for every integer v satisfying (3).
    for b in (2,3,4,5):
        for m in range(1,81):
            e,w,largest=prefix(m,b)
            for L in range(1,6):
                P=b**L
                lower=max(largest+1,P//b)
                ps=primes[bisect_left(primes,lower):bisect_left(primes,P)]
                for tail in range(1,6):
                    D=w+L+tail
                    G=b**tail
                    if 2*w>=D or m*m>b**D or not ps:
                        continue
                    stats["prefix_width_cells"]+=1
                    if G>=m*P:
                        stats["direct_cells"]+=1
                        stats["equal_scale_cells"]+=int(G==m*P)
                        continue
                    Q=isqrt(P*m//G)
                    q,r,delta=approx(m,G,Q)
                    for p in ps:
                        left=(e*P+p)*G
                        start=left//(m*p)+1
                        stop=(left+G-1)//(m*p)+1
                        for v in range(start,stop):
                            n=m*p*v
                            R=n-left
                            require(0<R<G and b**(D-1)<=n<b**D)
                            N=p*(q*v-r)
                            require(0<N<=b**(2*D) and N%p==0)
                            require(q*v==N//p+r and 0<=r)
                            err=N*m-q*e*P*G
                            require(err==delta*p+q*R and err**2<4*P*G*m)
                            stats["relaxed_triples"]+=1
                            stats["empty_prefix_hits"]+=int(e==0)
                            stats["nonempty_prefix_hits"]+=int(e!=0)
                            stats["single_v_hits"]+=int(v==1)
                            stats["negative_error_hits"]+=int(err<0)
                            stats["positive_error_hits"]+=int(err>0)
    # If m=1 and T<P then G<=P/b<=p, contradicting p | R and 0<R<G.
    require(stats.pop("empty_prefix_hits")==0)
    # Additional synthetic endpoint data (not actual encodings):
    # v=1 with an artificial positive prefix, and m=1,T=P
    # with an interval centered at zero. The latter is normally
    # assigned to the direct count, but also satisfies the tiebreak.
    for m,e,P,p,G,v,R in ((7,2,16,13,2,1,1),(1,0,4,3,4,5,3)):
        require(m*p*v==(e*P+p)*G+R and 0<R<G)
        Q=isqrt(P*m//G)
        q,r,delta=approx(m,G,Q)
        N=p*(q*v-r)
        require(N>0 and (N*m-q*e*P*G)**2<4*P*G*m)
        stats["synthetic_empty_prefix"]+=int(e==0)
        stats["single_v_hits"]+=int(v==1)
    require(min(stats.values())>0)
    for name,value in sorted(stats.items()):
        print(name,value)


if __name__=="__main__":
    test()
