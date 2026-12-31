"""Check the last tables by propagating individual edges, without 4x4 blocks."""
from collections import Counter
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


def decode(word, text):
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
    return rows, value, demand, possible


def counts(word, text, x, y):
    """Count the original choices of x without and with the neighbour y."""
    rows,value,demand,possible = decode(word,text)
    table = Counter({(0,False):1})
    for h,d in enumerate(demand[x]):
        if not d:
            continue
        new = Counter()
        pool = [z for z in POOLS[h] if possible[x] & BIT[z]]
        for subset in combinations(pool,d):
            add = sum(value[z] for z in subset)
            for (v,yes),n in table.items():
                new[v+add,yes or y in subset] += n
        table = new
    return tuple(table[-4*value[x],use] for use in (False,True))


def check(word, text):
    _,value,demand,possible = decode(word,text)
    must = [0]*84

    def support(x):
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
                return 0,0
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
        return some,all_

    allowed = [0]*84
    forced = [0]*84
    refresh = list(V)
    rounds = 0
    # Use the same restrictions for all vertices of each round.
    while refresh:
        rounds += 1
        for x in refresh:
            allowed[x],forced[x] = support(x)
            if not allowed[x]:
                return rounds,'empty'
        refresh = []
        for x in V:
            yes = sum(BIT[y] for y in V if BIT[x] & forced[y])
            may = sum(BIT[y] for y in V if BIT[x] & allowed[y])
            if yes & ~allowed[x]:
                return rounds,'conflict'
            if yes & ~must[x] or possible[x] & ~may:
                refresh.append(x)
            possible[x] &= may
            must[x] |= yes
    raise ValueError('unresolved')


def main():
    records = Path(sys.argv[1]).read_text(encoding='ascii').splitlines()
    summary = Path(sys.argv[3]).read_text(encoding='ascii').splitlines()
    ensure(len(records) == len(summary), 'record count')
    example = Path(__file__).with_name('example.txt').read_text(encoding='ascii').strip()
    seen, outcomes = Counter(), Counter()
    found = False
    with open(sys.argv[2],encoding='ascii') as f:
        for line in f:
            num,data = line.split()
            n = int(num)
            ensure(1 <= n <= len(records), 'matrix index')
            word = records[n-1].split()[1]
            outcomes[check(word,data)] += 1
            seen[n] += 1
            if line.strip() == example:
                ensure(counts(word,data,25,14) == (0,22), 'forward edge')
                ensure(counts(word,data,14,25) == (116,0), 'reverse edge')
                found = True
    for i,line in enumerate(summary,1):
        ensure(seen[i] == int(line.split()[3]), 'individual count', i)
    ensure(found, 'missing example')
    ensure(outcomes == {(1,'conflict'):446,(2,'empty'):67}, 'round counts')
    print('Excluded by single-edge propagation:',sorted(outcomes.items()))


if __name__ == '__main__':
    main()
