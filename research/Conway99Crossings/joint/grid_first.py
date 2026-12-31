"""Reverse the order of the last checks. Use ordinary integer tuples here.

The optional second output of corners.cpp contains exactly those complete
tables for which no zero grid has just one varying disjoint group.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

PAIRS = tuple(combinations(range(7), 2))
GROUPS = [tuple(range(4*g, 4*g+4)) for g in range(21)]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def add(x, y):
    return tuple(a+b for a,b in zip(x,y))


def totals(parts, n):
    sums = {(0,)*n}
    for options in parts:
        sums = {add(a,b) for a in sums for b in options}
    return sums


def fails(word, raw):
    columns = [j for j in range(21) if word[2*j] != '-']
    n = len(columns)
    require(len(raw) == 84*n and set(raw) <= set('0123456'), 'row data')
    rows = [tuple(int(c)-4 for c in raw[i:i+n]) for i in range(0,len(raw),n)]
    demand = []
    for x,row in enumerate(rows):
        g = x//4
        d = [2 if h == g else 1-len(set(PAIRS[g]).intersection(p))
             for h,p in enumerate(PAIRS)]
        for h,v in zip(columns,row):
            d[h] -= v
        require(sum(d) == 12 and min(d) >= 0 and max(d) <= 4, 'row degree')
        demand.append(d)

    for x,row in enumerate(rows):
        parts = [[],[]]
        size = [1,1]
        for g,count in enumerate(demand[x]):
            if not count:
                continue
            pool = [y for y in GROUPS[g] if x != y and demand[y][x//4]]
            options = {tuple(map(sum,zip(*(rows[y] for y in choice))))
                       for choice in combinations(pool,count)}
            if not options:
                return True
            k = int(size[0] > size[1])
            parts[k].append(options)
            size[k] *= len(options)
        left,right = (totals(part,n) for part in parts)
        target = tuple(-4*v for v in row)
        if not any(tuple(a-b for a,b in zip(target,s)) in right for s in left):
            return True
    return False


def main():
    source = Path(__file__).with_name('last.txt')
    words = [s.split()[1] for s in source.read_text(encoding='ascii').splitlines()]
    counts = Counter()
    with open(sys.argv[1], encoding='ascii') as stream:
        for line in stream:
            index,raw = line.split()
            i = int(index)
            require(1 <= i <= len(words), 'matrix number')
            require(fails(words[i-1],raw), 'no individual contradiction')
            counts[i] += 1
    require(counts == {4:8,22:1105}, 'residual counts')
    print('After the zero-grid test: 8 + 1105 tables. All fail a single-corner equation.')


if __name__ == '__main__':
    main()
