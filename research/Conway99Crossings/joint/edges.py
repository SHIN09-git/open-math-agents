"""Check the last tables by propagating individual edges, without 4x4 blocks."""
from collections import Counter, deque
from itertools import combinations
from pathlib import Path
import sys

from points import PAIRS, ensure

V = range(84)
BIT = [1 << x for x in V]
POOLS = [tuple(range(4*h,4*h+4)) for h in range(21)]


def pack(r):
    # No equality of sums can hide a carry. Each digit of a candidate
    # sum plus 4 times the source lies in [-64,32].
    return sum(x << (7*i) for i,x in enumerate(r))


def sums(parts):
    # Keep union and intersection of all edge sets summing to each value.
    table = {0:(0,0)}
    for part in parts:
        new = {}
        for a,(some,all_) in table.items():
            for b,m in part:
                u,v = new.get(a+b,(0,-1))
                new[a+b] = (u | some | m, v & (all_ | m))
        table = new
    return table


def check(word, text):
    ids = [i for i in range(21) if word[2*i] != '-']
    size = len(ids)
    ensure(len(text) == 84*size, 'corner vector length')
    rows = [[int(c)-4 for c in text[x*size:(x+1)*size]] for x in V]
    ensure(all(-4 <= v <= 2 for r in rows for v in r), 'entry range')
    value = list(map(pack,rows))
    demand = []
    for x in V:
        e = x//4
        d = [2 if f == e else 1-len(set(PAIRS[e]) & set(p)) for f,p in enumerate(PAIRS)]
        for f,k in zip(ids,rows[x]):
            d[f] -= k
        ensure(sum(d) == 12 and min(d) >= 0 and max(d) <= 4, 'row degree')
        demand.append(d)

    possible = [sum(BIT[y] for y in V if x != y and demand[y][x//4] and demand[x][y//4])
                for x in V]
    must = [0]*84
    queue = deque(sorted(V,key=lambda x:-max(rows[x])))
    waiting = set(queue)
    while queue:
        x = queue.popleft()
        waiting.remove(x)
        goal = -4*value[x]
        parts = [[],[]]
        sizes = [1,1]
        for h,d in enumerate(demand[x]):
            if not d:
                continue
            pool = [y for y in POOLS[h] if BIT[y] & possible[x]]
            fixed = sum(BIT[y] for y in POOLS[h]) & must[x]
            options = []
            for ys in combinations(pool,d):
                bits = sum(BIT[y] for y in ys)
                if bits & fixed == fixed:
                    options.append((sum(value[y] for y in ys),bits))
            if not options:
                return True
            k = int(sizes[0] > sizes[1])
            sizes[k] *= len(options)
            parts[k].append(options)
        left,right = map(sums,parts)
        some,all_ = 0,-1
        for s,(a,b) in left.items():
            if goal-s in right:
                c,d = right[goal-s]
                some |= a | c
                all_ &= b | d
        if not some:
            return True
        changed = (possible[x] ^ some) | (must[x] ^ all_)
        possible[x],must[x] = some,all_
        while changed:
            bit = changed & -changed
            changed -= bit
            y = bit.bit_length()-1
            if bit & all_:
                must[y] |= BIT[x]
            else:
                possible[y] &= ~BIT[x]
            if y not in waiting:
                queue.append(y)
                waiting.add(y)
    return False


def main():
    lines = Path(sys.argv[1]).read_text(encoding='ascii').splitlines()
    seen = Counter()
    counts = Path(sys.argv[3]).read_text(encoding='ascii').splitlines()
    ensure(len(lines) == len(counts), 'record count')
    with open(sys.argv[2],encoding='ascii') as f:
        for line in f:
            num,data = line.split()
            n = int(num)
            ensure(1 <= n <= len(lines), 'matrix index')
            word = lines[n-1].split()[1]
            ensure(check(word,data), 'unresolved table', n)
            seen[n] += 1
    for i,line in enumerate(counts,1):
        ensure(seen[i] == int(line.split()[3]), 'individual count', i)
    print('Excluded by single-edge propagation:',sum(seen.values()))


if __name__ == '__main__':
    main()
