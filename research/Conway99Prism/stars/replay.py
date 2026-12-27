"""Replay the 18-prism exclusion. Run with --help for modes and sample selection."""
from __future__ import annotations

import argparse
import csv
import gzip
import os
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path

import prepare
from prepare import require

HERE = Path(__file__).resolve().parent
BRANCHES = [name + str(i) for i in range(1, 7) for name in ("tried", "kept")]
SEARCH = ["row", "q", "h", "padded", "pairs", *BRANCHES,
          "lookups", "joins", "passed_filter", "forwarded", "zero"]
EXTEND = ["slots", "read", "invalid", *[f"rank{i}" for i in range(9)], "tests",
          *[f"pass{i}" for i in range(1, 13)], "survivors"]
FIELDS = ["case", "orbit", *SEARCH, "sha256", *EXTEND]


def key(row):
    return row["case"], int(row["orbit"])


def select(rows, case=None, orbit=None):
    return [r for r in rows if (case is None or case == r["case"])
            and (orbit is None or orbit == int(r["orbit"]))]


def load_tables():
    prepare.check_prism()
    n, low, target = prepare.in_phase()
    print(f"In phase: {n:,} subsets, sum >= 60 * ({low}) > {target}", flush=True)
    tables = {case: prepare.build(case) for case in "AB"}
    with (HERE / "results.csv").open(encoding="ascii", newline="") as handle:
        reader = csv.DictReader(handle)
        require(reader.fieldnames == FIELDS, "unexpected results.csv header")
        rows = list(reader)
    expected = [(case, index) for case in "AB" for index in tables[case].centres]
    require([key(r) for r in rows] == expected, "incomplete or duplicate centre list")
    for r in rows:
        case, index = key(r)
        label = f"{case} / {index}"
        tab = tables[case]
        s = tab.representatives[index]
        require([int(r[k]) for k in ("row", "q", "h")] ==
                [s, tab.q[s], prepare.h(tab.rows[s])], f"wrong centre at {label}")
        require(all(int(r[k]) >= 0 for k in SEARCH + EXTEND), f"negative count at {label}")
        require(int(r["read"]) == int(r["forwarded"]) ==
                int(r["invalid"]) + sum(int(r[f"rank{i}"]) for i in range(9)),
                f"candidate count mismatch at {label}")
        require(1 <= int(r["slots"]) <= 12 and int(r["survivors"]) == 0,
                f"unresolved centre at {label}")
    return tables, rows


def from_archive(rows):
    """Use the count and SHA-256 for each contiguous block, including empty ones."""
    with gzip.open(HERE / "candidates.txt.gz", "rb") as handle:
        for r in rows:
            block = b"".join(handle.readline() for _ in range(int(r["forwarded"])))
            verify_block(r, block)
            yield r, block
        require(handle.read(1) == b"", "trailing records in archive")


def verify_block(r, block):
    require(block.count(b"\n") == int(r["forwarded"]), f"bad record count at {key(r)}")
    require(sha256(block).hexdigest() == r["sha256"], f"bad digest at {key(r)}")


def compile_programs(cxx, work, names):
    for name in names:
        subprocess.run([cxx, "-std=c++20", "-O3", "-march=native",
                        str(HERE / f"{name}.cpp"), "-o", str(work / name)], check=True)


def numbers(args):
    raw = subprocess.check_output([str(x) for x in args])
    return list(map(int, raw.split()))


def report(rows):
    for case in "AB":
        sample = select(rows, case)
        if sample:
            def total(col):
                return sum(int(r[col]) for r in sample)
            ranks = {j: total(f"rank{j}") for j in range(9) if total(f"rank{j}")}
            print(f"{case}: {len(sample)} centres, {total('forwarded'):,} forwarded, "
                  f"{total('invalid'):,} invalid, PSD counts by rank {ranks}, "
                  f"after 1/2/3 slots {total('pass1')}/{total('pass2')}/{total('pass3')}, "
                  f"{total('survivors')} survivors")


def replay(args, work):
    tables, rows = load_tables()
    sample = select(rows, args.case, args.orbit)
    require(sample, "the specified orbit is not a centre")
    all_centres = len(sample) == len(rows)
    for case, table in tables.items():
        (work / f"{case}.txt").write_bytes(table.serialized)
    archived = {}
    if args.mode != "search":
        wanted = set(map(key, sample))
        archived = {key(r): data for r, data in from_archive(rows) if key(r) in wanted}
    names = ["extend"] if args.mode == "archive" else ["extend", args.mode]
    compile_programs(args.cxx, work, names)

    def task(r):
        case, index = key(r)
        table = work / f"{case}.txt"
        file = work / f"{case}{index}.out"
        rem = file.with_suffix(".rem")
        if args.mode == "archive":
            file.write_bytes(archived[key(r)])
        elif args.mode == "search":
            obs = numbers([work / "search", table, index, file])
            require(obs == [int(r[k]) for k in SEARCH], f"search mismatch at {key(r)}")
            verify_block(r, file.read_bytes())
        else:
            run_audit(work, table, index, file, archived[key(r)], r)
        obs = numbers([work / "extend", table, index, file, rem])
        require(rem.read_bytes() == b"", f"unresolved star at {key(r)}")
        expected = [int(r[k]) for k in ["row", *EXTEND]]
        if args.mode == "audit":
            # This traversal prunes non-PSD rows earlier. The extension
            # counters count tests after all pairwise filters have passed.
            expected[2] -= expected[3]
            expected[3] = 0
        require(obs == expected, f"extension mismatch at {key(r)}: {obs} != {expected}")
        return key(r)

    print(f"Running {args.mode} on {len(sample)} centres with {args.jobs} worker(s)", flush=True)
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for i, _ in enumerate(pool.map(task, sample), 1):
            if i % 50 == 0 or i == len(sample):
                print(f"Checked {i}/{len(sample)} centres", flush=True)
    report(sample)
    if not all_centres:
        print("Partial run only.")
    elif args.mode == "archive":
        print("Archive and second pass verified. The first pass was not rerun.")
    else:
        print("Full enumeration and second pass verified.")


def multiset(data, contacts):
    """Canonicalize a star without relying on neighbour or pair ordering."""
    from collections import Counter
    result = Counter()
    for line in data.splitlines():
        values = list(map(int, line.split()))
        require(len(values) == 10, "malformed candidate")
        s, *v, det = values
        loose = tuple(sorted(v[:contacts]))
        pairs = tuple(sorted(tuple(sorted(v[j:j + 2])) for j in range(contacts, 8, 2)))
        result[s, loose, pairs, det] += 1
    return result


def run_audit(work, table, index, file, original, r):
    obs = numbers([work / "audit", table, index, file])
    require(len(obs) == 18 and obs[:2] == [int(r["row"]), int(r["pairs"])],
            f"pair list mismatch at {key(r)}")
    good = int(r["forwarded"]) - int(r["invalid"])
    require(obs[-2:] == [good, good - int(r["rank8"])], f"rank mismatch at {key(r)}")
    contacts = 6 - 2 * int(r["h"])
    actual = multiset(file.read_bytes(), contacts)
    expected = multiset(original, contacts)
    require(sum(actual.values()) == good and not (actual - expected),
            f"unexpected star at {key(r)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mode", choices=("archive", "search", "audit"), default="archive",
                        help="check the archived candidates, rerun the fast traversal, "
                             "or rerun the separate exact traversal")
    parser.add_argument("--case", choices=list("AB"))
    parser.add_argument("--orbit", type=int, help="zero-based orbit ID in results.csv")
    parser.add_argument("--jobs", type=int, default=1, help="parallel centre processes")
    parser.add_argument("--cxx", default=os.environ.get("CXX", "g++"))
    parser.add_argument("--temp-parent", type=Path, help="parent for a new temporary directory")
    args = parser.parse_args()
    if args.jobs < 1 or (args.orbit is not None and not args.case):
        parser.error("use --jobs >= 1 and specify --case with --orbit")
    with tempfile.TemporaryDirectory(prefix="prism-", dir=args.temp_parent) as folder:
        replay(args, Path(folder))


if __name__ == "__main__":
    main()
