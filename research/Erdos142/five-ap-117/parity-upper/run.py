#!/usr/bin/env python3
"""Run disjoint groups, resuming only complete on-disk records."""
import argparse
from pathlib import Path
import subprocess
import sys

def check(data,g):
    rows = [list(map(int,r.split())) for r in data.decode('ascii').splitlines()]
    if len(rows)!=2:
        raise ValueError("row count")
    for p,row in enumerate(rows):
        if (len(row)!=33 or row[:2]!=[g,p] or min(row)<0
                or row[2]>256 or row[5]>row[4] or sum(row[8:])!=row[4]):
            raise ValueError(f"bad row {g} {p}")
    return rows

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--exe',type=Path,default=Path('search'))
    a.add_argument('--dir',type=Path,default=Path('shards'))
    a.add_argument('--start',type=int,default=0)
    a.add_argument('--stop',type=int,default=1024)
    a.add_argument('--step',type=int,default=1)
    opt=a.parse_args()
    if not 0<=opt.start<opt.stop<=1024 or opt.step<1:
        a.error('invalid range')
    opt.dir.mkdir(exist_ok=True,parents=True)
    for g in range(opt.start,opt.stop,opt.step):
        out=opt.dir/f'{g:04d}.txt'
        if out.is_file():
            check(out.read_bytes(),g)
            continue
        data=subprocess.check_output([str(opt.exe.resolve()),str(g)])
        rows=check(data,g)
        tmp=out.with_suffix('.tmp')
        tmp.write_bytes(data)
        tmp.replace(out)
        print(g,rows[0][5],rows[1][5],file=sys.stderr,flush=True)

if __name__=='__main__':
    main()
