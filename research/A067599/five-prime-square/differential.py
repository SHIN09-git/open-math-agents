#!/usr/bin/env python3
"""Arbitrary-precision differential check of real cells and offset controls."""
from functools import lru_cache
from math import gcd,isqrt
from pathlib import Path
import subprocess
import sys

U64=2**64


def require(ok,why):
    if not ok:
        raise ValueError(why)


@lru_cache(None)
def prime(v):
    if v<2:return False
    if v==2:return True
    return v%2==1 and all(v%i for i in range(3,isqrt(v)+1,2))


@lru_cache(None)
def below(v):
    while not prime(v):v-=1
    return v


@lru_cache(None)
def above(v):
    while not prime(v):v+=1
    return v


def case(t,a):
    j=len(str(t))
    T=10**j
    u=100*T
    h=2**a*t*t
    g=gcd(h,u)
    tail=10*T+10*t+2
    k=int(f'2{a}')
    return (tail%g==0 and (u//g%2 or tail//g%2)
            and k*T*10**4<h<(k+1)*T*10**7)


def natural():
    tails={11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}
    for j in range(3,10):
        lo=10**(j-1)
        hi=min(10*lo-1,239791576)
        for i in (0,1,2,5,9,13,17,23,29,30):
            t=lo+(hi-lo)*i//30
            tails.add(above(t) if t<hi-1000 else below(t))
    for t in sorted(tails):
        j=len(str(t))
        for a in range(2,40):
            if not case(t,a):
                if a in (2,9,10,39):
                    yield 0,t,a,3,1,1
                continue
            for i in range(1,j+1):
                lo=max(3,10**(i-1))
                hi=min(10**i-1,t-3)
                if hi<lo: continue
                qs={above(lo),below(hi),above(lo+(hi-lo)//2),above(lo+(hi-lo)//9)}
                for q in sorted(z for z in qs if z!=5 and lo<=z<=hi):
                    for R in range(i,j+1):
                        for S in range(R,j+1):
                            yield 0,t,a,q,R,S


def planted():
    for t0 in (99991,999983,9999991,99999989,150000000,210000000,239791576):
        t=below(t0)
        r,s=below(8*t//10),below(9*t//10)
        qs={3,7,11,19,101,997,below(7*t//10)}
        for k in range(4,10):
            q=above(10**(k-1))
            if q<r:qs.add(q)
        for q in sorted(qs):
            yield 1,t,2,q,r,s


def check(t,a,q,i,j,reply,counts):
    T=10**len(str(t))
    R,S=10**i,10**j
    H=2**a*t*t
    if not case(t,a):
        require(reply=='tail','invalid tail survived')
        counts['outer_rejections']+=1
        return
    require(reply!='tail','valid tail discarded')
    if reply=='range':
        A=int(f'2{a}')
        base=10**len(str(q))*R*S*T*10**4
        r0=max(q+1,R//10)
        s0=max(r0+1,S//10)
        r1=min(t-2,R-1)
        s1=min(t-1,S-1)
        require(r0>r1 or s0>s1 or H*q*r0*s0>=(A+1)*base or H*q*r1*s1<=A*base,
                ('unsafe width rejection',t,a,q,i,j))
        counts['width_rejections']+=1
        return
    # Independent route: congruence in the unknown product z=r*s.
    # Write the full decimal code including its zero-filled field endpoints.
    zero=int(f'2{a}{q}1'+'0'*i+'1'+'0'*j+'1'+str(t)+'2')
    scale=100*T
    M=H*q
    g=gcd(scale,M)
    require(zero%g==0,'suffix')
    m=scale//g
    z0=(zero//g)*pow(M//g,-1,m)%m
    start=(zero+M-1)//M
    end=(zero+scale*(100*R*S-1))//M
    lifts=ordered=total=0
    for z in range(start+(z0-start)%m,end+1,m):
        lifts+=1
        full=M*z
        r,s=divmod((full-zero)//scale,10*S)
        if R//10<=r<R and S//10<=s<S and q<r<s<t and r%2 and s%2 and r!=5 and s!=5:
            require(int(f'2{a}{q}1{r}1{s}1{t}2')==full,'decimal reconstruction')
            require(z!=r*s or not (prime(r) and prime(s)),'equality')
            ordered+=1;total+=q*r*s+t
    fields=reply.split()
    require(len(fields)==5 and fields[0]=='natural','missing reply')
    direct,x,y,w=map(int,fields[1:])
    factor=1 if direct else 8
    require((x,y,w)==(lifts*factor,ordered*factor,total*factor%U64),
            ('differential mismatch',t,a,q,i,j,reply,lifts,ordered,total))
    counts['cells']+=1
    counts['quotient_lifts']+=lifts
    counts['ordered']+=ordered
    counts['broad_replies']+=direct


def main():
    exe=Path(sys.argv[1] if len(sys.argv)>1 else './probe').resolve()
    rows=list(natural())+list(planted())
    request=''.join(' '.join(map(str,v))+'\n' for v in rows)
    result=subprocess.run([str(exe)],input=request,text=True,stdout=subprocess.PIPE,check=True)
    out=result.stdout.splitlines()
    require(len(out)==len(rows),'row count')
    counts=dict(outer_rejections=0,width_rejections=0,cells=0,quotient_lifts=0,
                ordered=0,broad_replies=0,planted=0)
    for row,reply in zip(rows,out):
        if row[0]:
            require(reply=='planted','synthetic control')
            counts['planted']+=1
        else:
            check(*row[1:],reply,counts)
    print(' '.join(f'{k} {v}' for k,v in counts.items()))


if __name__=='__main__':
    main()
