#!/usr/bin/env python3
"""Small exact diagnostics for convex.md, not a proof of the theorem."""
from fractions import Fraction as Q
from itertools import product
from math import prod


def require(ok):
    if not ok:
        raise ArithmeticError("check failed")


def optimize():
    for t in range(3,40):
        denom=2*t*t-3*t-1
        w=Q(t*t-2*t-1,denom)
        a=Q(t*t-t-2,denom)
        require(0<w<Q(1,2))
        require(w+(1-w)/t==w+(1-2*w)*Q(t-1,t+1)==a)
        require(Q(9,17)-a==Q((t-5)**2,17*denom))
    print("cut intersections verified for t=3..39")
    count=0
    for D in range(1,301):
        for w in range((D+1)//2):
            for h in range(max(2,(D+1)//2-w),(D-w)//5+1):
                # delta=17*w-7*D and eta=D-w-5*h
                a=min(w+h,Q(2*D-w,3))
                require(a+(Q(abs(17*w-7*D),17)+Q(D-w-5*h,5))/8<=Q(9*D,17))
                count+=1
    print("five-block envelope checks",count)


def test_boxes():
    cases=points=0
    for b,t in ((2,2),(2,3),(2,4),(3,2),(3,3)):
        for widths in product((2,3),repeat=t):
            P=[b**(h-1) for h in widths]
            C=[b**(1+sum(widths[i+1:])) for i in range(t)]
            values={sum(x*c for x,c in zip(z,C)) for z in
                    product(*(range(1-p,p) for p in P))}
            require(len(values)==prod(2*p-1 for p in P))
            for m in (1,2,3,7,39):
                require(sum(x%m==0 for x in values)<=1+2*max(values)//m)
            points+=len(values)
            cases+=1
    print("difference boxes",cases,"injective images",points)


def curvature():
    cases=0
    for t in range(2,7):
        x=list(range(2,t+2))
        C=[2**(2*i+1) for i in range(t)]
        D=1+sum(c*a for c,a in zip(C,x))
        for u in product((-2,-1,0,1,2),repeat=t):
            if not any(u):
                continue
            require(sum(Q(v*v,a*a) for v,a in zip(u,x)) >
                    Q(sum(c*v for c,v in zip(C,u))**2,D**2))
            cases+=1
    print("negative directional curvatures",cases)


if __name__=="__main__":
    optimize()
    test_boxes()
    curvature()
