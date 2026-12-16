#!/usr/bin/env python3
"""Read the ordered cells or compare all freshly produced range jobs."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys
from run_cube import expected, payload, require, FIELDS, COUNT, TOP

HERE = Path(__file__).resolve().parent
PART = 192
ROWS = 853
TOTAL_FIELDS = FIELDS[4:]


def chunks(data):
    lines = data.splitlines(keepends=True)
    require(len(lines) == ROWS, "expected cell count")
    return {f"cells-{i//PART:02d}.txt": b"".join(lines[i:i+PART])
            for i in range(0, ROWS, PART)}


def records(rows):
    return "".join(" ".join(map(str, row))+"\n" for row in rows).encode("ascii")


def unpack(directory):
    plan = expected()
    require(sum(map(len, plan.values())) == ROWS, "coverage plan")
    rows = []
    if directory is None:
        lines = []
        for p in range((ROWS+PART-1)//PART):
            piece = (HERE/f"cells-{p:02d}.txt").read_text("ascii").splitlines()
            require(len(piece) == min(PART, ROWS-p*PART), "piece size")
            lines.extend(piece)
    for i in range(COUNT):
        if directory is None:
            decoded = []
            for line in lines[len(rows):len(rows)+len(plan[i])]:
                row = list(map(int, line.split()))
                require(len(row) == 1+len(FIELDS) and row[0] == i, "range id")
                decoded.append(" ".join(f"{k} {v}" for k,v in zip(FIELDS, row[1:]))+"\n")
            raw = "".join(decoded).encode("ascii")
        else:
            raw = (directory/f"{i:02d}.txt").read_bytes()
        rows.extend((i, *row) for row in payload(raw, plan[i]))
    return rows


def report(rows):
    def totals(subset):
        r = {k: sum(v[j+1] for v in subset)
             for j,k in enumerate(FIELDS) if k in TOTAL_FIELDS}
        r["sum"] %= 2**64
        r["cells"] = len(subset)
        return r

    data = records(rows)
    summary = dict(terminal_bound=TOP, jobs=COUNT, total=totals(rows),
                   terminal_exponent_cells=sum(row[3] == 1 for row in rows),
                   terminal_exponent_pairs=sum(row[4] for row in rows if row[3] == 1),
                   by_terminal_digits={j: totals([r for r in rows if r[1] == j])
                                       for j in range(2, 10)},
                   canonical_sha256=sha256(data).hexdigest())
    files = chunks(data)
    files["report.json"] = (json.dumps(summary, sort_keys=True, indent=2)+"\n").encode("ascii")
    return files


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--dir", type=Path, help="fresh output of run_cube.py")
    ap.add_argument("--collect", type=Path, help="new folder; requires --dir")
    a = ap.parse_args()
    if a.collect and not a.dir:
        ap.error("--collect requires --dir")
    files = report(unpack(a.dir))
    if a.collect:
        a.collect.mkdir(parents=True, exist_ok=False)
        for name,data in files.items():
            (a.collect/name).write_bytes(data)
    else:
        for name,data in files.items():
            require(data == (HERE/name).read_bytes(), "mismatch: "+name)
    sys.stdout.buffer.write(files["report.json"])


if __name__ == "__main__":
    main()
