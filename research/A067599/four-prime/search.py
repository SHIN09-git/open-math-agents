#!/usr/bin/env python3
"""Exhaust all repeated-largest-prime candidates with four distinct primes.

No floating point, external tables or probabilistic primality tests.
Run with Python 3.10+. The search space and arithmetic are justified in proof.md.
"""
from bisect import bisect_left, bisect_right
from collections import Counter
from hashlib import sha256
from math import gcd, isqrt
import json

MAX_S = 2_398_000


def width(n):
    return 10**len(str(n))


def iroot(u,k):
    if k==1: return u
    if k==2: return isqrt(u)
    lo,hi = 0,u+1
    while hi-lo>1:
        m = (lo+hi)//2
        if m**k<=u:
            lo = m
        else:
            hi = m
    return lo


def primes_to(n):
    mark = bytearray(b"\x01")*(n+1)
    mark[:2] = bytes(2)
    for p in range(2,isqrt(n)+1):
        if mark[p]:
            mark[p*p::p] = bytes(1+(n-p*p)//p)
    return mark,[i for i,b in enumerate(mark) if b]


def prefixes(primes,d):
    D = width(d)
    upper = MAX_S if d==2 else iroot(10**7*D-1,d-1)
    # Parity of the whole integer is the parity of its last exponent.
    first = [2] if d%2==0 else primes[1:bisect_left(primes,upper)]
    for p in first:
        if p==5 and d%5:
            continue
        P = width(p)
        for a in range(2 if d==2 else 1,33):
            h,A = p**a,p*width(a)+a
            if h>=10**6*P*width(a):
                continue
            for sw in range(len(str(p)),len(str(upper))+1):
                S = 10**sw
                for rw in range(len(str(p)),sw+1):
                    R = 10**rw
                    for qw in range(len(str(p)),rw+1):
                        Q = 10**qw
                        q0 = max(p+1,Q//10)
                        r0 = max(q0+1,R//10)
                        s0 = max(7,r0+1,S//10)
                        if q0>=Q or r0>=R or s0>upper or s0>=S:
                            continue
                        top = (A+1)*Q*R*S*D
                        low = h*s0**d
                        if 100*top<=low*q0*r0:
                            continue
                        for b in range(1,21):
                            B,v = width(b),q0**b
                            if v>=10**6*Q*B or top*10*B<=low*v*r0:
                                continue
                            for c in range(1,15):
                                C,z = width(c),r0**c
                                if z>=10**6*R*C or top*B*C<=low*v*z:
                                    continue
                                s1 = min(S-1,upper,iroot((top*B*C-1)//(h*v*z),d))
                                yield p,a,h,A,Q,q0,b,B,R,r0,c,C,S,s0,s1


def check():
    mark,primes = primes_to(MAX_S)
    result = []
    common = []
    for d in range(2,12):
        D = width(d)
        counts = Counter()
        transcript = sha256()
        for p,a,h,A,Q,q0,b,B,R,r0,c,C,S,s0,s1 in prefixes(primes,d):
            counts["tuples"]+=1
            U = C*S*D
            const = (((A*Q*B+b)*R)*C+c)*S*D+d
            step = B*R
            base = q0*step+r0
            div = gcd(h,U)
            left,right = bisect_left(primes,s0),bisect_right(primes,s1)
            counts["last_primes"]+=right-left
            for k in range(left,right):
                s = primes[k]
                N0 = const+s*D
                if N0%div:
                    continue
                counts["after_gcd"]+=1
                M = s**d
                w = (-N0*pow(U,-1,M))%M
                w += ((base-w+M-1)//M)*M
                stop = min(Q-1,s-2)*step+min(R-1,s-1)
                for W in range(w,stop+1,M):
                    counts["lifted"]+=1
                    q,r = divmod(W,step)
                    if not (q0<=q<Q and r0<=r<R and q<r<s):
                        continue
                    if not mark[q] or not mark[r]:
                        continue
                    counts["prime_pairs"]+=1
                    entry = (p,a,q,b,r,c,s,d)
                    encoded = int("".join(map(str,entry)))
                    if encoded!=N0+U*W or encoded%M:
                        raise ArithmeticError(("congruence",entry))
                    transcript.update((" ".join(map(str,entry))+"\n").encode("ascii"))
                    if (encoded//M)%h==0:
                        common.append(entry)
                    if h*q**b*r**c*M==encoded:
                        raise ArithmeticError(("FIXED POINT",entry,encoded))
        result.append({"d":d, **{k:counts[k] for k in
            ("tuples","last_primes","after_gcd","lifted","prime_pairs")},
            "survivors":0,"prime_pair_sha256":transcript.hexdigest()})
    encoded = json.dumps(sorted(common),separators=(",",":")).encode("ascii")
    return {"max_s_inclusive":MAX_S,"rows":result,
            "common_count":len(common),"common_sha256":sha256(encoded).hexdigest(),
            "last_primes":sum(r["last_primes"] for r in result),
            "lifted":sum(r["lifted"] for r in result),
            "prime_pairs":sum(r["prime_pairs"] for r in result),
            "fixed_points":0}


if __name__=="__main__":
    print(json.dumps(check(),indent=2))
