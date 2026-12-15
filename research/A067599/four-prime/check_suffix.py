#!/usr/bin/env python3
"""Independent quotient-side check. No import from search.py.

Uses the final decimal suffix modulo a power of ten and an Euler sieve.
The wider first-digit bound deliberately admits extra cases.
"""
from bisect import bisect_left, bisect_right
import json
from hashlib import sha256


def sieve(limit):
    comp = bytearray(limit+1)
    ps = []
    for v in range(2,limit+1):
        if not comp[v]:
            ps.append(v)
        for t in ps:
            j = t*v
            if j>limit:
                break
            comp[j]=1
            if v%t==0:
                break
    return comp,ps


def check(d,composite,primes,common):
    dscale = 10 if d<10 else 100
    max_digits = 7 if d==2 else 4
    last = primes[:bisect_left(primes,10**max_digits)]
    powers = [s**d for s in last]
    first = [2] if d%2==0 else last[1:]
    terminal = lifts = passed = 0
    for p in first:
        min_width = len(str(p))
        for a in range(2 if d==2 else 1,33):
            pscale = 10 if a<10 else 100
            h = p**a
            A = int(str(p)+str(a))
            for lq in range(min_width,max_digits+1):
                Q = 10**lq
                l = max(Q//10,p+1)
                if l>=Q:
                    continue
                for lr in range(lq,max_digits+1):
                    R = 10**lr
                    m = max(R//10,l+1)
                    if m>=R:
                        continue
                    for ls in range(lr,max_digits+1):
                        S = 10**ls
                        w = max(S//10,m+1,7)
                        if w>=S:
                            continue
                        # Use only the leading prime, not its exponent digits:
                        # N < (p+1) * pscale * Q * D(b) * R * D(c) * S * D(d).
                        ceiling = (p+1)*pscale*Q*R*S*dscale
                        minimum = h*w**d
                        if minimum*l*m>=100*ceiling:
                            continue
                        for b in range(1,21):
                            bscale = 10 if b<10 else 100
                            u = h*l**b
                            if u*m*w**d>=10*bscale*ceiling:
                                continue
                            for c in range(1,15):
                                cscale = 10 if c<10 else 100
                                upper = (ceiling*bscale*cscale-1)//(u*m**c)
                                left = bisect_left(last,w)
                                right = min(bisect_left(last,S),bisect_right(powers,upper))
                                if right<=left:
                                    continue
                                terminal+=right-left
                                tail = cscale*S*dscale
                                lower_head = ((A*Q+l)*bscale+b)*R+m
                                for i in range(left,right):
                                    s,M = last[i],powers[i]
                                    suffix = (c*S+s)*dscale+d
                                    # K=N/s^d. Since s is coprime to 10,
                                    # K is fixed modulo the entire suffix scale.
                                    residue = suffix*pow(M,-1,tail)%tail
                                    upper_head = ((A*Q+min(s-2,Q-1))*bscale+b)*R+min(s-1,R-1)
                                    start = (lower_head*tail+suffix+M-1)//M
                                    stop = (upper_head*tail+suffix)//M
                                    for K in range(start+(residue-start)%tail,stop+1,tail):
                                        lifts += 1
                                        if K%h:
                                            continue
                                        n = K*M
                                        head = n//tail
                                        r = head%R
                                        q = head//R//bscale%Q
                                        if not (l<=q<r<s and m<=r):
                                            continue
                                        if composite[q] or composite[r]:
                                            continue
                                        if str(n)!="".join(map(str,(p,a,q,b,r,c,s,d))):
                                            continue
                                        passed+=1
                                        if (h<10**6*10**len(str(p))*pscale and
                                            l**b<10**6*Q*bscale and
                                            m**c<10**6*R*cscale and
                                            u*m**c*M<(A+1)*Q*bscale*R*tail):
                                            common.append((p,a,q,b,r,c,s,d))
                                        if h*q**b*r**c==K:
                                            raise ArithmeticError((p,a,q,b,r,c,s,d,n))
    return {"d":d,"last_primes":terminal,"lifts":lifts,
            "product_checks":passed,"fixed_points":0}


if __name__=="__main__":
    composite,primes = sieve(9_999_999)
    common=[]
    rows=[check(d,composite,primes,common) for d in range(2,12)]
    blob=json.dumps(sorted(common),separators=(",",":")).encode("ascii")
    print(json.dumps({"rows":rows,"common_count":len(common),
                      "common_sha256":sha256(blob).hexdigest()},indent=2))
