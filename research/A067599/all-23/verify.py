#!/usr/bin/env python3
"""Check the terminal-field ledger, not the search logic itself."""
import argparse
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import sys
from run import HERE, key, names, payload, require


def saved(name):
    if name!="coverage.txt":
        return (HERE/name).read_bytes()
    chunks=[]
    for i,lines in enumerate((324,309,306)):
        data=(HERE/f"coverage-{i:02d}.txt").read_bytes()
        require(data.count(b"\n")==lines and data.endswith(b"\n"),"split length")
        chunks.append(data)
    raw=b"".join(chunks)
    require(len(raw)==39825 and sha256(raw).hexdigest()==
            "2b33d7c0de6a94b19dfaa19babe8f2e9c1f3f99df552bb7bd4764e8f604c1966",
            "reassembled coverage SHA-256")
    return raw


def process(directory):
    if directory is None:
        ledger=saved("coverage.txt").split(b"BEGIN ")
        require(ledger[0]==b"" and len(ledger)==len(names())+1,"job count")
    chunks=[]
    rows=defaultdict(lambda:[0,0,0])
    report={"digits":23,"parts":len(names())}
    for j,job in enumerate(names()):
        mark=(key(job)+"\n").encode("ascii")
        if directory is None:
            record=ledger[j+1]
            require(record.startswith(mark),"job order")
            data=record[len(mark):]
        else:
            data=(directory/(key(job)+".txt")).read_bytes()
        values=payload(data,job)
        chunks.append(b"BEGIN "+mark+data)
        if job[0]=="small":
            report["one_to_three"]=values
        else:
            for pair,counts in values.items():
                for i,value in enumerate(counts):
                    rows[pair][i]+=value
    raw=b"".join(chunks)
    report["coverage_sha256"]=sha256(raw).hexdigest()
    report["wide_by_last_exponent_and_factor_count"]=[
            {"last_exponent":c,"factor_count":k,"prefixes":v[0],"intervals":v[1],
             "tests":v[2]} for (c,k),v in sorted(rows.items())]
    report["wide_total_tests"]=sum(v[2] for v in rows.values())
    report["integer_matches_before_final_primality"]=1
    report["composite_exception"]={"value":2592,"fixed_prime_power":32,
                                     "last_base":9,"last_exponent":2}
    report["fixed_points"]=0
    return {"coverage.txt":raw,
            "report.json":(json.dumps(report,indent=2,sort_keys=True)+"\n").encode("ascii")}


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--dir",type=Path)
    ap.add_argument("--collect",type=Path)
    a=ap.parse_args()
    if a.collect and not a.dir:
        ap.error("collection requires a complete output directory")
    files=process(a.dir)
    if a.collect:
        a.collect.mkdir(parents=True,exist_ok=False)
        for name,data in files.items():
            (a.collect/name).write_bytes(data)
    else:
        for name,data in files.items():
            require(saved(name)==data,"different "+name)
    sys.stdout.buffer.write(files["report.json"])
