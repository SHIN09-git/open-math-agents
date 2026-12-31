"""The last 513 tables violate a two-group test. No neighbour search.

Run without arguments to inspect the stored example, or pass the individual
survivor file emitted by corners.cpp. All indices are decoded from last.txt.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
PAIRS = [''.join(e) for e in combinations('0123456', 2)]


def require(ok, why):
    if not ok:
        raise ValueError(why)


def separate(cols, blocks, base, column, exception):
    # On a zero grid, all four rows have to take one neighbour from
    # each disjoint group. Every disjoint group sends each vertex once.
    require(base not in cols and column in cols, 'grid or column')
    require(all(set(row) == {0} for row in blocks[base]), 'nonzero base')
    k = cols.index(column)
    values = {h: tuple(row[k] for row in block)
              for h,block in blocks.items() if set(base).isdisjoint(h)}
    require(len(values) == 10 and exception in values, 'disjoint groups')
    varying = {h for h,a in values.items() if len(set(a)) > 1}
    require(varying <= {exception}, 'unexpected variation')
    return values[exception]


def inspect(cols, line):
    number, data = line.split()
    require(number == '22', 'matrix number')
    require(len(data) == 84*len(cols) and set(data) <= set('0123456'), 'row format')
    rows = [tuple(int(c)-4 for c in data[i:i+len(cols)])
            for i in range(0,len(data),len(cols))]
    blocks = {h: rows[4*i:4*i+4] for i,h in enumerate(PAIRS)}
    a = separate(cols, blocks, '13', '05', '46')
    b = separate(cols, blocks, '24', '06', '35')
    return a,b


def main(cols):
    require(len(sys.argv) <= 2, 'expected at most one survivor file')
    example = (HERE/'example.txt').read_text(encoding='ascii').strip()
    a,b = inspect(cols, example)
    require(a == (1,0,-1,0) and b == (1,0,0,-1), 'example values')
    print('Example, 46 at 05 and 35 at 06:', a,b)
    if len(sys.argv) == 1:
        return
    census = Counter()
    with open(sys.argv[1], encoding='ascii') as stream:
        for line in stream:
            a,b = inspect(cols, line)
            hit = (len(set(a)) > 1, len(set(b)) > 1)
            require(any(hit), 'unresolved table')
            census[hit] += 1
    require(census == {(True,False):28, (False,True):24, (True,True):461}, 'census')
    print('Zero-grid contradictions: 28 first only, 24 second only, 461 both.')


if __name__ == '__main__':
    records = (HERE/'last.txt').read_text(encoding='ascii').splitlines()
    index,word = records[21].split()[:2]
    require(index == '98' and len(word) == 42, 'matrix record')
    cols = [p for i,p in enumerate(PAIRS) if word[2*i:2*i+2] != '--']
    require(len(cols) == 12, 'matrix size')
    main(cols)
