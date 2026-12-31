"""Independent reconstruction of the ten rows of scores.txt.

The matrix generator works on the six missing pairs away from the isolate.
The scoring step uses two individual pairings and does not assume every
degree-four multigraph decomposes into them. Python 3.10+, standard library.
"""
import sys
from collections import Counter
from itertools import combinations_with_replacement

from check import HERE, nine
from audit import PAIRS, V, matchings, neighbours, parse, require


def gram_matrices(graph):
    """The six core columns sum to zero. They determine all incident columns."""
    core = [e for e in PAIRS if 6 not in e and e not in graph]
    require(len(core) == 6 and all(6 not in e for e in graph), "isolate must be 6")
    edges = core + [(i, 6) for i in range(6)]
    adjacent = [[j for j, e in enumerate(core) if i in e] for i in range(6)]

    def bounds(e, f):
        if e == f:
            return (4, 6, 8)
        if set(e).intersection(f):
            return range(-8, 1)
        return range(-12, 5)

    def allowed(e):
        choices = [bounds(e, f) for f in edges]
        # Fill the core. Close the sums at an endpoint's last occurrence.
        closing = [[j for j in range(6) if max(adjacent[j]) == t] for t in range(6)]
        total = [0]*6

        def extend(x, val):
            i = len(x)
            if i == 6:
                yield x + tuple(-t for t in total)
                return
            a, b = core[i]
            for v in choices[i]:
                if i == 5 and val + v != 0:
                    continue
                total[a] += v
                total[b] += v
                if all(-total[k] in choices[6+k] for k in closing[i]):
                    yield from extend(x+(v,), val+v)
                total[a] -= v
                total[b] -= v

        return list(extend((), 0))

    # Each bit indexes one possible row. Assign a row, intersect the
    # remaining domains with the bit masks for the required entries.
    rows = [allowed(e) for e in edges]
    indexes = []
    for domain in rows:
        by_col = [dict() for _ in edges]
        for number, row in enumerate(domain):
            for j, value in enumerate(row):
                by_col[j][value] = by_col[j].get(value, 0) | (1 << number)
        indexes.append(by_col)

    matrix = [None]*12

    def visit(todo):
        if not todo:
            yield edges, tuple(matrix)
            return
        i = min(todo, key=lambda j: todo[j].bit_count())
        active = todo.pop(i)
        while active:
            bit = active & -active
            active ^= bit
            row = rows[i][bit.bit_length()-1]
            child = {}
            for j, domain in todo.items():
                selected = domain & indexes[j][i].get(row[j], 0)
                if not selected:
                    break
                child[j] = selected
            else:
                matrix[i] = row
                yield from visit(child)

    yield from visit({j: (1 << len(d))-1 for j, d in enumerate(rows)})


class Base:
    def __init__(self, adj, i, *, price=None, bonus=None):
        self.i = i
        self.labels = [j for j in V if i != j and j not in adj[i]]
        self.pairs = list(combinations_with_replacement(self.labels, 2))
        self.degree = d = len(adj[i])
        beta = (0,24,6,24,0)[d]
        self.allowance = 8*beta//3 + {3: 4, 4: 24}.get(d, 0)

        def score(j, k):
            if j == k:
                return -2*beta if j == 6 else 2*beta
            share = k in adj[j]
            r = [min(2,len(adj[l])-share) for l in (j,k)]
            # Directly maximize over the degree and the mark of the target.
            source = sum(24+beta//2 if l == 6 else 12*(len(adj[l])==1) for l in (j,k))
            return max(24*sum(min(a, t) for a in r)
                       + (48+beta-beta*(6 in (j,k)) if t==0 else 24*(t==1))
                       for t in range(3)) - source

        signatures = []
        for matching in matchings(tuple(j for j in self.labels for _ in range(2))):
            counts = Counter(matching)
            signatures.append(tuple(counts[e] for e in self.pairs))
        profiles = {bytes(map(int.__add__, a, b))
                    for a,b in combinations_with_replacement(signatures, 2)}
        # The line-budget proof reuses the pairing index with different
        # per-pair weights and a loop-dependent allowance.
        weights = [(price or score)(*e) for e in self.pairs]
        self.records = []
        for v in profiles:
            value = self.allowance + sum(k*w for k,w in zip(v, weights))
            loops = tuple(v[self.pairs.index((l,l))] if l in self.labels else 0 for l in V)
            if bonus is not None:
                value += bonus(loops) - self.allowance
            self.records.append((value, loops, v))
        self.records.sort()
        self.limit = self.records[-1][0]
        self.masks = []
        for j in range(len(self.pairs)):
            # Form each integer bit set once, using a packed array of bytes.
            parts = [bytearray((len(profiles)+7)//8) for _ in range(5)]
            for k, (_, _, v) in enumerate(self.records):
                parts[v[j]][k//8] |= 1 << (k % 8)
            a, masks = 0, []
            for h in parts:
                a |= int.from_bytes(h, "little")
                masks.append(a)
            self.masks.append(masks)

    def choices(self, cols, g):
        indices = {j: cols.index(tuple(sorted((self.i,j)))) for j in self.labels}
        live = -1
        for k, (a,b) in enumerate(self.pairs):
            v = g[indices[a]][indices[b]]
            cap = (8-v)//2 if a==b else min(4,-v)
            live &= self.masks[k][cap]
            if not live:
                return 0
        return live

    def distinct(self, live, lower):
        visited = set()
        while live:
            k = live.bit_length()-1
            weight, loops, _ = self.records[k]
            if weight <= lower:
                return
            if loops not in visited:
                yield weight, loops
                visited.add(loops)
            live ^= 1 << k


def verify(code, target):
    graph = parse(code)
    adj = neighbours(graph)
    base = [Base(adj,i) for i in V]
    order = sorted(V,key=lambda i: len(base[i].labels))
    m = sum(set(e).isdisjoint(f) for i,e in enumerate(graph) for f in graph[:i])
    start = -8*24*m
    best = target-1
    count = 0
    loops = [None]*7

    def combine(options, score, remaining, slot):
        nonlocal best
        if slot == 7:
            for i in V:
                a = sum(l[i] for l in loops)
                b = sum(loops[i])
                h = sum(v for (j,k),v in inner.items()
                        if i in (j,k) and not (loops[j][k] or loops[k][j]))
                if len(adj[i]) == 3 and (a,b,h)==(0,2,2):
                    score -= 12
                if len(adj[i]) == 4 and h:
                    score -= 72 if h == 4 else 24
            best = max(best, score)
            return
        i, domain, maximum = options[slot]
        remaining -= maximum
        for value, row in base[i].distinct(domain, best-score-remaining):
            if all(row[j]+loops[j][i] in (0,inner.get(tuple(sorted((i,j))),0))
                   for j, _, _ in options[:slot]):
                loops[i] = row
                combine(options,score+value,remaining,slot+1)

    for cols, gram in gram_matrices(graph):
        count += 1
        top = sum(b.limit for b in base)
        candidates = []
        for i in order:
            live = base[i].choices(cols,gram)
            if not live:
                break
            maximum = base[i].records[live.bit_length()-1][0]
            top += maximum - base[i].limit
            if top + start <= best:
                break
            candidates.append((i,live,maximum))
        else:
            inner = {e:(8-gram[j][j])//2 for j,e in enumerate(cols)}
            combine(candidates, start, top, 0)
    return count, best


def main():
    rows = (HERE/"scores.txt").read_text(encoding="ascii").splitlines()
    require([line.split()[0] for line in rows] == nine(), "input graph list")
    for i, line in enumerate(rows):
        if len(sys.argv)>1 and i not in map(int, sys.argv[1:]):
            continue
        code, n, score = line.split()
        result = verify(code, int(score))
        print(code, *result, flush=True)
        require(result == (int(n), int(score)), "matrix count or bound")


if __name__ == "__main__":
    main()
