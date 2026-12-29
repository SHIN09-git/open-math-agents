"""Check the census, first moments, section counts and block-table replays.

Input files are unmodified stdout from 'nine --grams --blocks ...'.
The default requires the complete search. With --subset it still requires
all parts and all first moments of each graph that appears in the input.
"""

import argparse
from collections import Counter
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha256
from itertools import permutations
from pathlib import Path
import subprocess

from first import reconstruct, tag, PAIRS, representatives
from replay import decode, replay


def require(test, reason):
    if not test:
        raise ValueError(reason)


def graph_order():
    """Order the independent census by the first mask in each orbit."""
    graphs = list(representatives(ten=True))
    require(len(graphs) == 75, "wrong census size")
    bits = {p: 1 << i for i, p in enumerate(PAIRS)}
    actions = [tuple(bits[tuple(sorted((p[i], p[j])))] for i, j in PAIRS)
               for p in permutations(range(7))]
    by_mask = {}
    for graph in graphs:
        smallest = min(sum(a[i] for i in graph) for a in actions)
        require(smallest not in by_mask, "isomorphic graphs")
        by_mask[smallest] = graph
    return [by_mask[m] for m in sorted(by_mask)]


def first_key(edges, digits):
    """Compute the upper triangle of the first moment of a B record."""
    text = digits.encode("ascii")
    out = []
    for i, e in enumerate(edges):
        start = 44*e + i
        for j in range(start, 44*e + 11):
            v = text[j] + text[j+11] + text[j+22] + text[j+33] - 4*ord("4")
            out.append(chr(ord("a") + v + 8))
    return "".join(out)


class Section:
    """One graph, possibly spread over several files."""

    def __init__(self, index, edges, sample):
        self.index = index
        self.edges = edges
        self.graph = tag(edges)
        self.grams = {}
        self.counts = Counter()
        self.divisor = None
        self.parts = set()
        self.sample = sample
        self.replayed = 0

    def begin(self, part, divisor):
        if self.divisor is None:
            self.divisor = divisor
        require(divisor == self.divisor and part not in self.parts, "inconsistent or repeated part")
        self.parts.add(part)
        self.subtotal = Counter()
        self.pending = set()
        self.accepted = 0
        self.previous = None
        self.key = None
        self.orbit = None

    def block(self, fields):
        label, graph, w, text = fields
        weight = int(w)
        require(graph == self.graph and 1 <= weight <= 5040, "block header")
        if label == "OPEN":
            require(self.previous == (w, text), "orphan or repeated OPEN")
            self.accepted += 1
            self.previous = None
            return
        require(len(text) == 924 and text.isascii() and text.isdecimal()
                and max(text) <= "6", "block digits")
        key = first_key(self.edges, text)
        if not self.pending:
            self.key, self.orbit = key, weight
        require(key == self.key and weight == self.orbit, "mixed block group")
        digest = sha256(text.encode("ascii")).digest()
        require(digest not in self.pending, "duplicate B record")
        self.pending.add(digest)
        self.previous = (w, text)
        if self.replayed < self.sample:
            table, basis, check = decode(graph, weight, text)
            require(key == check, "table first moment")
            replay(table, basis)
            self.replayed += 1

    def gram(self, fields):
        _, graph, key, *numbers = fields
        weight, paths, single, blocks, opened = map(int, numbers)
        require(graph == self.graph and len(key) == 66 and key not in self.grams,
                "duplicate or incorrect first moment")
        require(1 <= weight <= 5040 and 0 <= opened <= blocks <= single <= paths
                and not (paths % weight or single % weight), "invalid weighted count")
        require(blocks == weight*len(self.pending) and opened == weight*self.accepted,
                "inconsistent B or OPEN total")
        if self.pending:
            require((self.key, self.orbit) == (key, weight), "incorrect first moment for B")
        # Sorted per first moment, so the digest is independent of partitioning.
        h = sha256()
        h.update((" ".join(fields[2:]) + "\n").encode("ascii"))
        for value in sorted(self.pending):
            h.update(value)
        self.grams[key] = (weight, h.digest())
        self.subtotal.update(first=weight, reps=1, live=weight*int(paths > 0), paths=paths,
                             single=single, blocks=blocks, opened=opened,
                             rows=len(self.pending), rare=self.accepted)
        self.pending.clear()
        self.accepted = 0
        self.previous = None

    def close(self, fields):
        require(not self.pending and fields[2] == fields[14] == "|"
                and int(fields[1]) == self.index and "".join(fields[3:14]) == self.graph,
                "bad section trailer")
        first, *counts = map(int, fields[15:])
        names = ("reps", "live", "paths", "single", "blocks", "opened")
        require(counts == [self.subtotal[k] for k in names], "section totals")
        if not hasattr(self, "first"):
            self.first = first
        require(self.first == first, "first count differs between parts")
        self.counts.update(self.subtotal)
        return self.subtotal

    def check(self):
        require(len(self.parts) == self.divisor, "missing part")
        require(self.counts["first"] == self.first, "missing first moments")
        expected = reconstruct(self.edges)
        require({k: w for k, (w, _) in self.grams.items()} == expected,
                f"first-moment or orbit mismatch in graph {self.index}")
        h = sha256()
        for key in sorted(self.grams):
            h.update(self.grams[key][1])
        return h.hexdigest()


def finish(program, batch, weight):
    """The independent process needs only the original B records."""
    result = subprocess.run([program], input=b"".join(batch), stdout=subprocess.PIPE)
    expected = f"B checked {len(batch)} weighted {weight} left 0"
    if result.returncode or result.stdout.decode("ascii").strip() != expected:
        raise ValueError(("independent check failed", batch[0][:30], result.stdout[:1200]))


class Replays:
    """Keep at most 2*jobs bounded batches in flight, including for a single log."""

    def __init__(self, pool, jobs, program):
        self.pool = pool
        self.limit = 2*jobs
        self.program = program
        self.pending = set()
        self.batch = []
        self.weight = 0
        self.count = 0
        self.total = 0

    def flush(self):
        if self.batch:
            self.pending.add(self.pool.submit(finish, self.program, self.batch, self.weight))
            self.count += len(self.batch)
            self.total += self.weight
            self.batch = []
            self.weight = 0
        if len(self.pending) >= self.limit:
            done, self.pending = wait(self.pending, return_when=FIRST_COMPLETED)
            for job in done:
                job.result()

    def add(self, line, weight):
        self.batch.append((line.rstrip("\r\n") + "\n").encode("ascii"))
        self.weight += weight
        if len(self.batch) == 512:
            self.flush()

    def check(self, sections):
        self.flush()
        for job in self.pending:
            job.result()
        require(self.count == sum(s.counts["rows"] for s in sections)
                and self.total == sum(s.counts["blocks"] for s in sections),
                "incomplete set of replays")


def read_file(path, sections, replays):
    counts = Counter()
    section = None
    with path.open(encoding="ascii") as source:
        require(next(source).strip() == "Labelled graphs: 203385", "census header")
        header = next(source).split()
        require(len(header) == 6 and header[0] == "Part"
                and header[2:] == ["symmetry", "1", "cuts", "1"], "search options")
        part, divisor = map(int, header[1].split("/"))
        require(0 <= part < divisor, "invalid part number")
        require(next(source).strip() ==
                "# index | F | first representatives live paths individual blocks open",
                "column header")
        for i, line in enumerate(source, 4):
            fields = line.split()
            require(fields and fields[0] in ("F", "B", "OPEN", "G"), f"{path}:{i}")
            label = fields[0]
            if section is None:
                graph = "".join(fields[3:14]) if label == "F" else fields[1]
                section = sections[graph]
                section.begin(part, divisor)
            if label == "F":
                counts.update(section.close(fields))
                section = None
                counts["sections"] += 1
            elif label == "G":
                section.gram(fields)
            else:
                section.block(fields)
                if label == "B":
                    replays.add(line, int(fields[2]))
        require(section is None and counts["sections"], f"incomplete file {path}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("logs", type=Path, nargs="+")
    parser.add_argument("--finish", type=Path, required=True, help="compiled finish.cpp")
    parser.add_argument("--subset", action="store_true", help="allow a proper subset of graphs")
    parser.add_argument("--sample", type=int, default=0, help="extra Python replays per graph")
    parser.add_argument("--jobs", type=int, default=1, help="simultaneous finish processes")
    args = parser.parse_args()
    require(args.jobs > 0, "nonpositive process count")
    require(args.sample >= 0, "negative sample size")
    program = args.finish.resolve(strict=True)
    sections = {tag(edges): Section(i, edges, args.sample)
                for i, edges in enumerate(graph_order())}
    with ThreadPoolExecutor(args.jobs) as pool:
        replays = Replays(pool, args.jobs, program)
        for path in args.logs:
            read_file(path, sections, replays)
        selected = [s for s in sections.values() if s.parts]
        replays.check(selected)
    require(selected and (args.subset or len(selected) == 75), "incomplete graph list")
    columns = "first reps live paths single blocks opened rows rare".split()
    total = Counter()
    print("# id F", *columns, "sha256")
    for s in selected:
        digest = s.check()
        print(s.index, s.graph, *(s.counts[k] for k in columns), digest, flush=True)
        total.update(s.counts)
    if not args.subset:
        require(total["first"] == 69509 and total["reps"] == 42247, "census totals")
    print("Subset" if args.subset else "Total", len(selected), *(total[k] for k in columns))


if __name__ == "__main__":
    main()
