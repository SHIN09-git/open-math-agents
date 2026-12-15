#!/usr/bin/env python3
"""Check and summarize one complete classification log or a set of parts."""
import argparse
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent


def require(ok,reason):
    if not ok:
        raise ValueError(reason)


def summarize(paths):
    totals={c:[0]*8 for c in range(3,8)}
    for part,path in enumerate(paths):
        lines=path.read_text(encoding="ascii").splitlines()
        require(len(lines)==6 and lines[0]==f"part {part} of {len(paths)} test primes 2970",
                "part label or prime count")
        for c,line in enumerate(lines[1:],3):
            row=list(map(int,line.split()))
            require(len(row)==9 and row[0]==c and min(row)>=0,"fields")
            width,clean,local,cross,possible,kept,before,after=row[1:]
            require(width>=clean==local+cross+possible and possible>=kept and
                    before>=after and bool(after)==bool(kept),"row accounting")
            totals[c]=[x+y for x,y in zip(totals[c],row[1:])]
    expected=[2112301,3394,110,25,2]
    require([v[1] for v in totals.values()]==expected,"prefix counts")
    require(totals[7][4]==0,"seventh-power obstruction")
    summary=list(map(sum,zip(*totals.values())))
    return {"raw_rows":totals,"all_c":summary,
            "before_upper":f"0.{summary[-2]:024d}",
            "after_upper":f"0.{summary[-1]:024d}"}


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("paths",nargs="*",type=Path)
    args=ap.parse_args()
    print(json.dumps(summarize(args.paths or [HERE/"classification.txt"]),indent=2))
