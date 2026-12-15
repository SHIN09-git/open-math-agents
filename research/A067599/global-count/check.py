#!/usr/bin/env python3
"""Arithmetic checks only. See proof.md for the unrestricted theorem."""
from fractions import Fraction
from itertools import product
from math import isqrt


def require(ok):
    if not ok:
        raise ArithmeticError("check failed")


def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))


def scale(x,b):
    y=b
    while y<=x:
        y*=b
    return y


def blocks():
    total=0
    for p in range(2,65):
        if not prime(p):
            continue
        for a in range(1,81):
            target=p**(a-1)-a//p
            for b in list(range(2,65))+[target]:
                if b<2:
                    continue
                is_fixed=p*scale(a,b)+a==p**a
                rule=(a>=3 and a%p==0 and b==target)
                require(is_fixed==rule)
                total+=1
    require(2**4==2*6+4 and 3**3==3*8+3)
    print("single-block checks",total)


def optimization():
    for t in range(2,20):
        w=Fraction(t-2,2*t-3)
        value=Fraction(t*t-t-1,t*(2*t-3))
        require(value==w+(1-w)/t==w+(1-2*w)*Fraction(t-1,t))
        require(value<=Fraction(5,9))
        if t!=3:
            require(value<=Fraction(11,20))
    print("width envelopes checked for t=2..19")
    total=0
    for D in range(1,201):
        for w in range((D+1)//2):
            for h in range(max(2,(D+1)//2-w),(D-w)//3+1):
                # Absolute excess and spread in units of 1/3.
                delta=abs(3*w-D)
                eta=D-w-3*h
                require(18*min(w+h,Fraction(2*D-w,3))<=10*D-delta-eta)
                total+=1
    print("three-block envelope checks",total)


def collisions():
    # Positive synthetic affine-product equations. They need not be
    # fixed points: here we test the translation multiplicity
    # (including a direction with just one nonzero entry).
    total=translated=0
    for t in (2,3,4):
        for base in (2,3):
            C=[base**(1+3*(t-1-i)) for i in range(t)]
            for m in (5,7):
                eq={}
                for p in product(range(1,9),repeat=t):
                    a=m
                    for x in p:
                        a*=x
                    a-=sum(x*c for x,c in zip(p,C))
                    if a>0:
                        eq.setdefault(a,[]).append(p)
                for v in [(m,)+(0,)*(t-1),tuple([1]*(t-1)+[(-sum(C[:-1])*pow(C[-1],-1,m))%m])]:
                    require(any(v) and sum(c*x for c,x in zip(C,v))%m==0)
                    for a,points in eq.items():
                        counts={}
                        for p in points:
                            for j in range(5):
                                z=tuple(x+j*y for x,y in zip(p,v))
                                require((a+sum(x*c for x,c in zip(z,C)))%m==0)
                                counts[z]=counts.get(z,0)+1
                                translated+=1
                        require(max(counts.values())<=t)
                        total+=1
    require(total>0)
    print("synthetic equations/directions",total,"translates",translated)


if __name__=="__main__":
    blocks()
    optimization()
    collisions()
