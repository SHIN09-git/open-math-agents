#!/usr/bin/env python3
"""One job per ten million terminal bases. Reuse only validated complete jobs."""
import argparse
from pathlib import Path
import subprocess
import sys
from hashlib import sha256

HERE = Path(__file__).resolve().parent
TOP = 239791576
COUNT = 24
SOURCES = {'cube.cpp': '0bcb84c70a8ab72997cb0918cbd9686f838ef1e4efa0861ae6cdffc7b785df14',
           'tails.cpp': '84e9645ff1093074946f904534fc261b259789efe705083e8657fab3003fc93b',
           'tails.txt': 'afb904003d5880dc44b07f23e873cb034809a60a6ed442ae282edfaff5692bb8'}
FIELDS = "j a q tails boxes pairs coarse direct passed lifts ordered sum hits".split()


def require(ok, why):
    if not ok:
        raise ValueError(why)


def expected():
    for name,digest in SOURCES.items():
        require(sha256((HERE/name).read_bytes()).hexdigest()==digest,name)
    lines=(HERE/'tails.txt').read_text('ascii').splitlines()
    require(lines[0]=='prime_count 13150779','sieve count')
    plan={i:[] for i in range(COUNT)}
    for line in lines[1:]:
        i,j,a,n=map(int,line.split())
        require(2<=j<=9 and 2<=a<=39 and n>0,'tail cell')
        plan[i].extend((j,a,q,n) for q in range(1,j+1))
    for i,jobs in plan.items():
        require(bool(jobs)==(i not in (8,9)) and jobs==sorted(set(jobs)),f'missing/duplicate cells {i}')
    return plan


def bounds(i):
    return max(11,i*10**7),min(TOP,(i+1)*10**7-1)


def payload(data,job):
    lines=data.decode('ascii').splitlines()
    require(len(lines)==len(job),"unexpected hit or missing rows; inspect output")
    rows=[]
    for line,head in zip(lines,job):
        pair=line.split()
        require(pair[::2]==FIELDS and len(pair)==2*len(FIELDS),"invalid row")
        row=tuple(map(int,pair[1::2]))
        require(row[:4]==head,"tail coverage")
        j,a,q,t,b,p,c,d,l,x,o,s,h=row
        require(min(row)>=0 and 0<=b<=t*(j-q+1)*(j-q+2)//2 and
                b<=p and l<=c<=p and o<=x and s<2**64 and not h,"counts or hit")
        rows.append(row)
    return rows


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--dir',type=Path,required=True)
    ap.add_argument('--start',type=int,default=0)
    ap.add_argument('--stop',type=int,default=COUNT)
    ap.add_argument('--step',type=int,default=1)
    ap.add_argument('--jobs',nargs='+',type=int)
    args=ap.parse_args()
    plan=expected()
    jobs=args.jobs if args.jobs is not None else list(range(args.start,args.stop,args.step))
    require(jobs and all(i in plan for i in jobs) and len(jobs)==len(set(jobs)),"job range")
    args.dir.mkdir(parents=True,exist_ok=True)
    for i in jobs:
        dst=args.dir/f'{i:02d}.txt'
        if dst.exists():
            rows=payload(dst.read_bytes(),plan[i])
        else:
            tmp=dst.with_suffix('.tmp')
            lo,hi=bounds(i)
            with tmp.open('wb') as out:
                subprocess.run([str(HERE/'cube'),str(lo),str(hi),'2','39','1','9'],
                               stdout=out,check=True)
            rows=payload(tmp.read_bytes(),plan[i])
            tmp.replace(dst)
        print(i,len(rows),sum(r[5] for r in rows),sum(r[10] for r in rows),
              file=sys.stderr,flush=True)


if __name__=='__main__':
    main()
