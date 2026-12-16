#!/usr/bin/env python3
"""Execute and validate the 23-digit search in resumable, disjoint jobs."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PLAN = {"small":(1,0,0), "single":(32,1,1), "square":(8,2,2),
        "higher":(4,3,80)}


def require(cond,msg):
    if not cond:
        raise ValueError(msg)


def names():
    return [(kind,i) for kind,(count,_,_) in PLAN.items() for i in range(count)]


def key(job):
    kind,part=job
    return f"{kind}-{part:02d}"


def payload(data,job):
    lines=data.decode("ascii").splitlines()
    kind,index=job
    count,lo,hi=PLAN[kind]
    if kind=="small":
        require(index==0 and len(lines)==3 and
                lines[0]=="digits 23 sieve 1000000000 primes 50847534" and
                lines[1]=="integer 32 25 9 2 2592","unexpected small-domain candidate")
        require(2**5*9**2==2592 and 3*3==9,"composite final field")
        fields=lines[2].split()
        require(fields[::2]==["one","two","repeated_pairs","repeated","singles","hits"]
                and fields[-1]=="1","small-domain totals")
        result=dict(zip(fields[::2],map(int,fields[1::2])))
        require(len(result)==6 and min(result.values())>0,"small counts")
        return result
    require(lines and lines[0]==f"digits 23 sieve 100000000 count 5761455 part {index} of {count}",
            "wide sieve and partition")
    offset=1
    values={}
    for c in range(lo,hi+1):
        tests=0
        last=3
        while offset<len(lines) and lines[offset].startswith("c "):
            fields=lines[offset].split()
            require(len(fields)==12 and fields[::2]==["c","fields","prefixes","intervals","tests","hits"],
                    "wide data")
            cc,k,p,r,t,h=map(int,fields[1::2])
            require(cc==c and last<k<=11 and p>0 and r>=0 and t>=0 and h==0,
                    "wide candidate or field error")
            values[c,k]=[p,r,t]
            last=k
            tests+=t
            offset+=1
        require(offset<len(lines) and lines[offset]==f"summary {c} {tests} 0",
                f"unexpected integer candidate or missed run: {kind} {index} c={c}")
        offset+=1
    require(offset==len(lines),"extra lines")
    return values


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--dir",type=Path,required=True)
    ap.add_argument("--mode",choices=PLAN)
    ap.add_argument("--start",type=int,default=0)
    ap.add_argument("--step",type=int,default=1)
    ap.add_argument("--stop",type=int)
    a=ap.parse_args()
    work=[z for z in names() if a.mode is None or a.mode==z[0]]
    if a.stop is None:a.stop=len(work)
    if a.step<1 or not 0<=a.start<a.stop<=len(work):
        ap.error("invalid range")
    a.dir.mkdir(parents=True,exist_ok=True)
    for job in work[a.start:a.stop:a.step]:
        fn=a.dir/(key(job)+".txt")
        if fn.exists():
            payload(fn.read_bytes(),job)
            continue
        kind,part=job
        count,lo,hi=PLAN[kind]
        command=([str(HERE/"small"),"23"] if kind=="small" else
                 [str(HERE/"wide"),"23",str(lo),str(hi),str(part),str(count)])
        raw=subprocess.check_output(command)
        tmp=fn.with_suffix(".tmp")
        tmp.write_bytes(raw)
        payload(raw,job)
        tmp.replace(fn)
        print(key(job),raw.decode("ascii").splitlines()[-1],file=sys.stderr,flush=True)


if __name__=="__main__":
    main()
