#!/usr/bin/env python3
"""Audit the published ledger or compare freshly produced exhaustive runs.

Reading a report verifies arithmetic/consistency, not nonexistence.
For a negative result rerun the search; see README.md.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys
from run import check
from run_reference import parse, PARTS, GROUPS

HERE = Path(__file__).resolve().parent
MASK64 = (1 << 64)-1


def require(cond, label):
    if not cond:
        raise ValueError(label)


def witnesses():
    # The first construction is credited to RubberDuckDebug316 in the source.
    # The second is the other 118-site construction of dwilfand-sys.
    # See the links in proof.md. Masks use bit i for point i, not i-1.
    result = []
    for m in (0x7b1e2f5254473d6d2b9ab79dcd5bce,
              632781369084264153640320061850790878):
        points = {i for i in range(1,119) if m & (1 << i)}
        require(len(points) == 69 and 118 in points and m.bit_count() == 69,
                "lower-bound mask")
        count = 0
        for x in range(1,119):
            for d in range(1, (118-x)//4+1):
                count += 1
                require(not all(x+d*j in points for j in range(5)), "5-AP")
        require(len(points-{118}) == 68, "117 restriction")
        result.append({"mask": hex(m), "size117": 68, "size118": 69,
                       "progressions118": count})
    return result


def prefix_counts():
    # Unlike the search, directly test all 18-bit strings against a list.
    bad = [sum(1 << (a+j*d) for j in range(5))
           for a in range(18) for d in range(1, (17-a)//4+1)]
    require(len(bad) == 32, "prefix AP count")
    inv = pow(1664525, -1, 1 << 18)
    counts = [0]*GROUPS
    for u in range(1 << 18):
        if any(u & m == m for m in bad):
            continue
        i = (inv*(u-1013904223)) % (1 << 18)
        counts[i//256] += 1
    return counts


def compact(rows):
    out = []
    for g in range(GROUPS):
        for p in (0,1):
            row = rows[g,p].copy()
            while len(row)>9 and row[-1]==0:
                row.pop()
            out.append(" ".join(map(str,row))+"\n")
    return "".join(out).encode("ascii")


def load_ledger(data):
    lines = data.decode("ascii").splitlines()
    require(len(lines) == GROUPS*2, "ledger length")
    rows = {}
    for i, line in enumerate(lines):
        row = list(map(int,line.split()))
        require(9 <= len(row) <= 33 and row[:2]==[i//2,i%2], "ledger fields")
        rows[i//2,i%2] = row+[0]*(33-len(row))
    require(compact(rows) == data, "canonical format")
    return rows


def primary(directory):
    rows = {}
    for g in range(GROUPS):
        data = (directory/f"{g:04d}.txt").read_bytes()
        for p,row in enumerate(check(data,g)):
            rows[g,p] = row
    return rows


def reference(directory,rows):
    # Count ALL A, the opposite canonical orientation mapped back to the
    # primary orientation, its additive checksum, and each size bin.
    sums = {(g,p):[0]*28 for g in range(GROUPS) for p in (0,1)}
    headers = []
    for part in range(PARTS):
        data = (directory/f"{part:03d}.txt").read_bytes()
        digest = sha256(data).hexdigest()
        for p,(meta,groups) in enumerate(parse(data,part)):
            headers.append(" ".join(map(str,meta))+" "+digest+"\n")
            for g,row in enumerate(groups):
                target = sums[g,p]
                for i,m in enumerate(row):
                    target[i] += m
    for (g,p), vec in sums.items():
        vec[2] &= MASK64
        row = rows[g,p]
        require(vec == row[4:7]+row[8:], f"different counts: group={g} p={p}")
    return "".join(headers).encode("ascii")


def summarize(rows,part_data):
    counts = prefix_counts()
    lines = part_data.decode("ascii").splitlines()
    require(len(lines) == PARTS*2, "part count")
    result = {"groups": GROUPS, "parts": PARTS, "legal_prefixes": sum(counts),
              "lower": witnesses(), "by_parity": []}
    for p in (0,1):
        vals = [rows[g,p] for g in range(GROUPS)]
        for g,v in enumerate(vals):
            require(v[:3]==[g,p,counts[g]] and min(v)>=0 and v[5]<=v[4]
                    and sum(v[8:])==v[4] and v[6]<=MASK64,
                    f"invalid primary ledger at group={g} p={p}")
        tots = list(map(sum, zip(*vals)))
        headers = []
        for i,line in enumerate(lines[p::2]):
            *meta, digest = line.split()
            rec = list(map(int,meta))
            require(len(rec)==8 and rec[:2]==[i,p] and min(rec)>=0, "part fields")
            require(digest==lines[2*i].split()[-1] and len(digest)==64
                    and 0<=int(digest,16)<(1<<256), "part digest")
            require(rec[2] == len(range(i,252002 if p else 1066738,PARTS))
                    and rec[3] == len(range(i,252002,PARTS)), "inner coverage")
            headers.append(rec)
        ref = list(map(sum,zip(*headers)))
        require(2*tots[5]-tots[4]==ref[7]>=0, "reflection orbits")
        result["by_parity"].append({
            "p": p, "A_length": 59-p,
            "all_A": tots[4], "A_histogram": {str(35+j): k
                for j,k in enumerate(tots[8:]) if k},
            "tested_A": tots[5], "palindromic_A": ref[7],
            "canonical_sum_mod_2_64": tots[6]&MASK64,
            "primary_A_iterations": tots[3], "primary_B_iterations": tots[7],
            "reference_C_counts": ref[2:4], "reference_D_iterations": ref[4:6],
            "reference_B_iterations": ref[6]})
    result["tested_A_total"] = sum(x["tested_A"] for x in result["by_parity"])
    result["ledger_sha256"] = sha256(compact(rows)).hexdigest()
    result["parts_sha256"] = sha256(part_data).hexdigest()
    return (json.dumps(result,sort_keys=True,indent=2)+"\n").encode("ascii")


def saved(name):
    if name != "ledger.txt":
        return (HERE/name).read_bytes()
    pieces = []
    for i in range(8):
        piece = (HERE / f"ledger-{i:02d}.txt").read_bytes()
        require(piece.count(b"\n") == 256 and piece.endswith(b"\n"),
                f"invalid ledger split: {i}")
        pieces.append(piece)
    data = b"".join(pieces)
    require(len(data) == 169760 and sha256(data).hexdigest() ==
            "f231aaa6ba36e013b568797a5f2e9fb7c2e27267daae6ac76262b844074de9bf",
            "reassembled ledger length or SHA-256")
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--shards", type=Path, help="fresh primary outputs")
    parser.add_argument("--parts", type=Path, help="fresh reference outputs")
    parser.add_argument("--collect", type=Path, help="new report folder; needs both")
    a = parser.parse_args()
    if a.collect and not (a.parts and a.shards):
        parser.error("collection needs both search directories")
    rows = primary(a.shards) if a.shards else load_ledger(saved("ledger.txt"))
    headers = reference(a.parts, rows) if a.parts else (HERE/"parts.txt").read_bytes()
    report = summarize(rows,headers)
    files = {"ledger.txt": compact(rows), "parts.txt": headers, "report.json": report}
    if a.collect:
        a.collect.mkdir(parents=True,exist_ok=False)
        for name,data in files.items():
            (a.collect/name).write_bytes(data)
    else:
        for name,data in files.items():
            require(data==saved(name), f"mismatch: {name}")
    sys.stdout.buffer.write(report)


if __name__ == "__main__":
    main()
