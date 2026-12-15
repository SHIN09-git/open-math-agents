#!/usr/bin/env python3
"""Run 128 independent parts for the second search, with resumable outputs."""
import argparse
from pathlib import Path
import subprocess
import sys

PARTS = 128
GROUPS = 1024


def parse(data, part):
    lines = data.decode("ascii").splitlines()
    if len(lines) != 2*(GROUPS+1):
        raise ValueError("part length")
    result = []
    for p in (0, 1):
        offset = p*(GROUPS+1)
        record = list(map(int, lines[offset].split()))
        if (len(record) != 8 or min(record)<0 or record[:2] != [part,p]
                or record[2] != len(range(part, 252002 if p else 1066738, PARTS))
                or record[3] != len(range(part, 252002, PARTS))):
            raise ValueError(f"incomplete part {part} parity {p}")
        groups = []
        for g in range(GROUPS):
            row = list(map(int, lines[offset+1+g].split()))
            if (len(row) != 29 or row[0] != g or min(row)<0
                    or row[3] >= (1<<64) or sum(row[4:]) != row[1]):
                raise ValueError(f"part {part} parity {p} group {g}")
            groups.append(row[1:])
        result.append((record, groups))
    return result


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--exe", type=Path, default=Path("reference"))
    ap.add_argument("--dir", type=Path, default=Path("parts"))
    ap.add_argument("--start", type=int, default=0)
    ap.add_argument("--stop", type=int, default=PARTS)
    ap.add_argument("--step", type=int, default=1)
    opt = ap.parse_args()
    if not 0 <= opt.start < opt.stop <= PARTS or opt.step < 1:
        ap.error("invalid range")
    opt.dir.mkdir(parents=True, exist_ok=True)
    for part in range(opt.start, opt.stop, opt.step):
        out = opt.dir/f"{part:03d}.txt"
        if out.is_file():
            parse(out.read_bytes(), part)
            continue
        data = subprocess.check_output([str(opt.exe.resolve()), str(part)])
        rows = parse(data, part)
        tmp = out.with_suffix(".tmp")
        tmp.write_bytes(data)
        tmp.replace(out)
        print(part, rows[0][0][6], rows[1][0][6], file=sys.stderr, flush=True)


if __name__ == "__main__":
    main()
