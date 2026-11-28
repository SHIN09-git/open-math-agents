"""Recheck the witnesses. Use --replay-fibres to repeat the recorded exhaustive profiles."""
import argparse
import hashlib
import json
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from math import comb
from pathlib import Path
import re
import subprocess
import tempfile
import urllib.request

ROOT = Path(__file__).resolve().parent
CAP = (17, 17, 16, 16, 16)  # classes of x-1, in order
UPSTREAM = ("https://raw.githubusercontent.com/HBreitkreutz/open-math-agents/"
            "ed59d55e87b7a6eea0c33fdb8dbf4c1163b9fae2/research/erdos142/five-fibres/five_fibres.cpp")
BASE_SHA = "3e6e751b59e701c65853848a7301199d58f3f453af919e8c5c67c79ebb3dda05"
BUILD_SHA = "d60d8dc545d66c663f7eae5ed93901d6c655c0b4e310da73f9b8c885b3aaae33"
PROFILE = re.compile(r"s=(\d+) profile ([\d ]+) triples=(\d+) partial matches=(\d+) maximum available=(\d+) found=(\d+)")


def progressions():
    return [tuple(a + j*d for j in range(5)) for d in range(1, 30) for a in range(1, 118-4*d)]


def parse_profiles(text):
    rows = []
    for line in text.splitlines():
        if not line.startswith("s="):
            continue
        m = PROFILE.fullmatch(line)
        if not m:
            raise ValueError(f"Invalid profile row: {line}")
        s, sizes, triples, matches, available, found = m.groups()
        rows.append({"s": int(s), "sizes": list(map(int, sizes.split())),
                     "triples": int(triples), "matching": int(matches),
                     "max_available": int(available), "found": int(found)})
    return rows


def profiles_for(s, small):
    dense = [r for r in range(5) if r != s]
    deficit = small + sum(CAP[r] for r in dense) - 69
    result = set()
    for terms in product(range(deficit + 1), repeat=4):
        if sum(terms) != deficit:
            continue
        profile = list(CAP)
        profile[s] = small
        for r, d in zip(dense, terms):
            profile[r] -= d
        sizes = tuple(profile)
        if s == 3:
            sizes = min(sizes, (sizes[1], sizes[0], sizes[4], sizes[3], sizes[2]))
        result.add(sizes)
    return result


def check_witnesses(data):
    progress = progressions()
    assert len(progress) == 1653
    old = set(data["old"])
    assert len(old) == 68 and max(old) == 116
    assert not any(old.issuperset(e) for e in progress)
    for name in ("witness68", "near69", "balanced_near69"):
        row = data[name]
        points = set(row["points"])
        assert len(points) == row["size"] == len(row["points"])
        assert points <= set(range(1, 118)) and {1, 2, 116, 117} <= points
        assert len(points & old) == row["old_overlap"] <= 64
        assert [sum(x % 5 == r for x in points) for r in range(5)] == row["counts_mod_5"]
        found = [list(e) for e in progress if points.issuperset(e)]
        assert found == row["progressions"]
    assert data["witness68"]["size"] == 68 and not data["witness68"]["progressions"]
    assert data["near69"]["size"] == 69 and len(data["near69"]["progressions"]) == 1
    nearby = data["balanced_near69"]
    assert set(nearby["points"]) == set(data["witness68"]["points"]) | {26}
    assert nearby["progressions"] == [[13, 26, 39, 52, 65], [26, 39, 52, 65, 78]]
    print("Checked all 1,653 progressions: the 68-set has none. The two 69-sets have one and two.")


def check_profile_inventory(runs):
    for run in runs:
        sparse = (0, 2, 3) if run["selected"] == -1 else (run["selected"],)
        expected = {(s, k) for s in sparse for k in profiles_for(s, run["small"])}
        actual = {(row["s"], tuple(row["sizes"])) for row in run["profiles"]}
        assert actual == expected and len(actual) == len(run["profiles"])
        for row in run["profiles"]:
            assert row["found"] == 0 and row["max_available"] < run["small"]
    print(f"Checked the profile inventory and recorded bounds for {sum(len(r['profiles']) for r in runs)} cases.")


def check_exchange_inventory(data):
    old = set(data["old"])
    multiples = set(range(5, 118, 5))
    available_multiples = multiples - old
    assert len(available_multiples) == 20 and len(old & multiples) == 3
    total = comb(len(available_multiples), 3)
    for radius in (12, 13):
        rows = [r for r in data["exchange_shards"] if r["radius"] == radius]
        assert len(rows) == 6 and {r["shard"] for r in rows} == set(range(6))
        for r in rows:
            assert r["shards"] == 6 and r["total_anchors"] == total
            assert r["assigned_anchors"] == len(range(r["shard"], total, 6))
            assert r["witnesses"] == 0
        assert sum(r["assigned_anchors"] for r in rows) == total
        if radius == 12:
            reference = data["fresh_exchanges"]["mac-sparse"]
            extend = sum(r["extend"] for r in rows)
            cover = sum(r["cover"] for r in rows)
            assert f"radius 12 extend {extend} cover {cover} witnesses 0" in reference
    assert data["fresh_exchanges"]["mac-confirm-12"] == [
        "radius 12, removal masks visited 157836422, witness occurrences 0"]
    print(f"Checked the exchange records: all {total:,} anchor triples at deletion counts 12 and 13.")


def replay(runs, compiler, source, jobs):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        if source:
            original = source.read_bytes()
        else:
            with urllib.request.urlopen(UPSTREAM, timeout=60) as response:
                original = response.read()
        assert hashlib.sha256(original).hexdigest() == BASE_SHA
        cpp = work / "five_fibres.cpp"
        cpp.write_bytes(original)
        subprocess.run(["git", "apply", "--whitespace=nowarn", str(ROOT / "five_fibres.patch")],
                       cwd=work, check=True)
        assert hashlib.sha256(cpp.read_bytes().replace(b"\r\n", b"\n")).hexdigest() == BUILD_SHA
        binary = work / "fibres"
        subprocess.run([compiler, "-O3", "-march=native", "-std=c++20", str(cpp), "-o", str(binary)],
                       check=True)
        def run_profile(run):
            args = [str(binary), str(run["small"]), "1", str(run["selected"])]
            result = subprocess.run(args, text=True, stdout=subprocess.PIPE, check=True)
            assert parse_profiles(result.stdout) == run["profiles"]
            print(f"Reproduced size {run['small']}, representative {run['selected']}.", flush=True)
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            list(pool.map(run_profile, runs))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay-fibres", action="store_true")
    parser.add_argument("--source", type=Path, help="local copy of the pinned upstream C++ file")
    parser.add_argument("--cxx", default="c++")
    parser.add_argument("--jobs", type=int, choices=range(1, 7), default=1)
    args = parser.parse_args()
    data = json.loads((ROOT / "results.json").read_text(encoding="utf-8"))
    check_witnesses(data)
    check_profile_inventory(data["complete_fibre_runs"])
    check_exchange_inventory(data)
    if args.replay_fibres:
        replay(data["complete_fibre_runs"], args.cxx, args.source, args.jobs)


if __name__ == "__main__":
    main()
