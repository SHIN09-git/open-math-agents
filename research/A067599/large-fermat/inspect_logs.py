#!/usr/bin/env python3
"""Check the logs and, optionally, saved exact states. Not an exponentiation replay."""
import argparse
import hashlib
import json
from math import gcd
from pathlib import Path

HERE=Path(__file__).resolve().parent
D=83339
R=18446744073709551557
CHUNK=4096


def require(condition,message):
    if not condition:
        raise ArithmeticError(message)


def inspect(log,states):
    t=int(log.stem[1:])
    require(t in (3,4,5),"index")
    d=12460+83338*t
    n,remainder=divmod(35730*10**d+1,D)
    target=1<<(D-1)
    require(remainder==0 and n>target and n%2 and 10**(d-1)<=n<10**d,
            "candidate construction")
    rows=log.read_text(encoding="ascii").splitlines()
    require(rows[0]==f"t {t} digits {d} bits {n.bit_length()} n_mod {n%R} target_mod {target%R}",
            "candidate header")
    lengths=list(range(CHUNK,d,CHUNK))+[d]
    require(len(rows)==len(lengths)+2,"log length")
    for line,end in zip(rows[1:-1],lengths):
        k,h=map(int,line.split())
        require(k==end and 0<=h<R,"checkpoint sequence")
        if states is not None:
            f=states/f"chk{t}"/f"{end}.hex"
            value=int(f.read_text(encoding="ascii"),16)
            require(0<=value<n and value%R==h,"checkpoint fingerprint")
    label,name,number=rows[-1].split()
    require(label=="composite" and name=="gcd" and int(number)==1,
            "expected reported gcd")
    require(h!=target%R,"distinct fingerprints")
    if states is not None:
        require(value!=target and gcd(value-target,n)==1,"final state")
    return {"t":t,"digits":d,"bits":n.bit_length(),"steps":len(lengths),
            "n_mod":n%R,"reported_residue_mod":h,"prime_target_mod":target%R,
            "reported_gcd":int(number),
            "log_sha256":hashlib.sha256(log.read_bytes()).hexdigest()}


if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--states",type=Path,help="optional parent of chk3, chk4, ...")
    args=ap.parse_args()
    logs=sorted(HERE.glob("t[345].txt"))
    require(logs and [x.stem for x in logs]==[f"t{3+j}" for j in range(len(logs))],
            "expected consecutive logs from index three")
    print(json.dumps([inspect(log,args.states) for log in logs],indent=2))
