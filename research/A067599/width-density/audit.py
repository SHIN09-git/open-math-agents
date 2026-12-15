#!/usr/bin/env python3
"""Independent width and CRT checks on selected older certificates."""
from fractions import Fraction as F
from math import gcd,isqrt
from pathlib import Path
import argparse
import json
import subprocess

HERE=Path(__file__).resolve().parent
H=720
SCALE=10**12


def require(cond,msg):
    if not cond:
        raise ArithmeticError(msg)


def prime(n):
    return n>=2 and all(n%p for p in range(2,isqrt(n)+1))


def order(a,p):
    d=p-1
    # Try every divisor in increasing order.
    low=[]
    high=[]
    for i in range(1,isqrt(d)+1):
        if d%i==0:
            low.append(i)
            if d//i!=i:
                high.append(d//i)
    return next(i for i in low+high[::-1] if pow(a,i,p)==1)


def sieve():
    tests=[]
    for p in range(3,65537,2):
        if p==5 or not prime(p):
            continue
        h=order(10,p)
        k=h//gcd(h,H)
        if k==1 or prime(k):
            tests.append((p,h))
    return tests


def exact(J,m,e,d,tests):
    # Write x = e + d*i + d*n*j. Here i ranges from 0 to n-1.
    # Solve each test as a direct restriction on j via baby/giant steps.
    n=H//gcd(H,d)
    bans=[{} for _ in range(n)]
    for p,h in tests:
        if (m*J)%p==0:
            continue
        a=pow(10,d*n,p)
        t=h//gcd(h,d*n)
        require(t==1 or prime(t),"simple auxiliary order")
        s=isqrt(t)+1
        baby={pow(a,r,p):r for r in range(s)}
        giant=pow(a,-s,p)
        base=(-pow(J,-1,p)*pow(10,-e-1,p))%p
        step=pow(10,-d,p)
        for i in range(n):
            z=base
            for r in range(s):
                if z in baby:
                    j=(r*s+baby[z])%t
                    require((J*pow(10,e+d*i+d*n*j+1,p)+1)%p==0,"digit")
                    bans[i].setdefault(t,set()).add(j)
                    break
                z=(z*giant)%p
            base=(base*step)%p
    weight=F()
    for allowed in bans:
        survival=F(1)
        for t,v in allowed.items():
            survival*=F(t-len(v),t)
        weight+=survival
    return weight


def known(prefix_dir):
    rows=[]
    selected=0
    path=prefix_dir/"four-prime-widths"/"widths.txt"
    for line in path.read_text().splitlines():
        a=line.split()
        p,x,q,y,r,c=map(int,a[:6])
        J=int("".join(a[:6]))
        m=p**x*q**y*r**c-10
        e,d=map(int,a[7:9]) if a[6]=="W" else (None,None)
        full=(d is not None and H//gcd(H,d)<=24 and selected<8)
        if full:selected+=1
        rows.append((J,m,e,d,full))
    path=prefix_dir/"four-prime-cubic"/"matches.txt"
    for line in path.read_text().splitlines():
        p,x,q,y,r,e,J,m=map(int,line.split())
        require(J==int(f"{p}{x}{q}{y}{r}3") and m==p**x*q**y*r**3-10,
                "cubic encoding")
        rows.append((J,m,e,None,False))
    require(len(rows)==3594 and selected==8,"reference list")
    return rows


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--root",type=Path,default=HERE.parent)
    ap.add_argument("--exe",type=Path,default=HERE/"cross")
    args=ap.parse_args()
    rows=known(args.root)
    tests=sieve()
    data="".join(f"{J} {m} {int(full)}\n" for J,m,e,d,full in rows)
    answer=subprocess.check_output([str(args.exe.resolve())],input=data,text=True).splitlines()
    tag,small,size=answer[0].split()
    require(tag=="cycles" and int(size)==len(tests) and len(answer)==1+len(rows),"coverage")
    checked=nonempty=0
    for line,(J,m,e,d,full) in zip(answer[1:],rows):
        status,D,weight=map(int,line.split())
        require((status==2)==(e is not None),"membership")
        if e is not None:
            require((10*J*pow(10,e,m)+1)%m==0 and (d is None or d==D),
                    "period or width")
        if full:
            truth=exact(J,m,e,d,tests)
            n=H//gcd(H,d)
            require(0<=weight-SCALE*truth<=len(tests)*n,"outward rounding")
            checked+=1
            nonempty+=bool(truth)
    print(json.dumps({"small_units":int(small),"earlier_width_rows":len(rows),
                      "test_primes":len(tests),"exact_sieves":checked,
                      "nonempty_exact_sieves":nonempty},indent=2))


if __name__=="__main__":
    main()
