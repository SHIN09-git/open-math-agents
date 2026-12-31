"""Recover the whole Gram matrix from its entries at incident pairs.

All arithmetic, including elimination and the positive-semidefinite test,
is integral. This pass does not prescribe individual corners.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import gcd
import sys

from points import PAIRS, V, ensure


def read(word):
    ensure(len(word) == 42, 'word length')
    t = [[-1]*7 for _ in V]
    edges = []
    for k,(i,j) in enumerate(PAIRS):
        s = word[2*k:2*k+2]
        if s == '--':
            continue
        ensure(s in ('02','11','12','20','21','22'), 'bad deficits')
        t[i][j], t[j][i] = map(int, s)
        edges.append((i,j))
    ng = [tuple(j for j in V if t[i][j] >= 0) for i in V]
    return t, tuple(edges), ng


@cache
def multigraphs(deg):
    """All loopless multigraphs, encoded by multiplicities in pair order."""
    if not any(deg):
        return ((0,)*(len(deg)*(len(deg)-1)//2),)
    if 2*max(deg) > sum(deg) or sum(deg) % 2:
        return ()
    result = []

    def visit(left, first):
        j = len(first)+1
        if j == len(deg):
            if not left:
                rest = tuple(d-m for d,m in zip(deg[1:], first))
                result.extend(first+tail for tail in multigraphs(rest))
            return
        for k in range(min(left,deg[j])+1):
            visit(left-k, first+(k,))

    visit(deg[0], ())
    return tuple(result)


def add(x, y):
    return tuple(a+b for a,b in zip(x,y))


@cache
def choices(x, y, diagonals):
    """The two remote mate matchings and the matching between them."""
    both = set()
    for bits in product((0,1), repeat=y.count(1)):
        take = iter(bits)
        one = tuple(2*(next(take) if k == 1 else int(k == 2)) for k in y)
        two = tuple(2*k-h for k,h in zip(y,one))
        if one <= two:
            for a,b in product(multigraphs(one),multigraphs(two)):
                both.add(add(a,b))
    rest = tuple(2*(k-h) for k,h in zip(x,diagonals))
    ensure(min(rest) >= 0, 'negative degree')
    return sorted({add(a,b) for a in both for b in multigraphs(rest)})


def reduce_row(row):
    k = gcd(*row)
    return [x//k for x in row] if k > 1 else row


def psd(g):
    """Schur complement with a positive multiplier. A zero diagonal forces a zero row."""
    while g:
        a, *u = g[0]
        if a < 0 or (a == 0 and any(u)):
            return False
        tail = [r[1:] for r in g[1:]]
        if not a:
            g = tail
            continue
        g = [[a*b-x*y for b,y in zip(row,u)] for x,row in zip(u,tail)]
        scale = gcd(*(z for row in g for z in row))
        if scale > 1:
            g = [[z//scale for z in row] for row in g]
    return True


def pair(i, j):
    return (i,j) if i < j else (j,i)


@cache
def equations(f):
    n = len(f)
    fixed = [(i,i) for i in range(n)]
    starts = []
    for i in V:
        starts.append(len(fixed))
        incident = [f.index(pair(i,j)) for j in V if j != i and pair(i,j) in f]
        fixed.extend(pair(j,k) for j,k in combinations(incident,2))
    free = [p for p in combinations(range(n),2) if p not in fixed]
    ensure(len(free)+len(set(fixed)) == n*(n+1)//2, 'upper triangle')
    rows = [[0]*(len(free)+len(fixed)) for _ in range(7*n)]
    for k,(a,b) in enumerate(free+fixed):
        for i in f[b]:
            rows[7*a+i][k] = 1
        for i in f[a]:
            rows[7*b+i][k] = 1
    # Pivot every unprescribed column first. Never drop a free parameter.
    rank = 0
    indices = []
    for k in range(len(rows[0])):
        p = next((j for j in range(rank,len(rows)) if rows[j][k]), None)
        if p is None:
            continue
        if k < len(free):
            indices.append(k)
        rows[p], rows[rank] = rows[rank], rows[p]
        pivot = rows[rank]
        for j,row in enumerate(rows):
            if j != rank and row[k]:
                rows[j] = reduce_row([pivot[k]*a-row[k]*b for a,b in zip(row,pivot)])
        rank += 1
    m = len(free)
    for i,row in zip(indices,rows):
        ensure(row[i] and all(j == i or not row[j] for j in indices), 'elimination')
    rest = rows[len(indices):rank]
    ensure(all(not any(row[:m]) for row in rest), 'residual equation')
    return fixed, free, starts, list(zip(indices,rows)), [r[m:] for r in rest]


def complete(m, pivots, known):
    """Every free entry is integral and in [-8,8] by Cauchy-Schwarz."""
    extra = sorted(set(range(m)) - {k for k,_ in pivots})
    rhs = [(k,r,-dot(r[m:],known)) for k,r in pivots]
    for values in product(range(-8,9),repeat=len(extra)):
        result = [0]*m
        for j,x in zip(extra,values):
            result[j] = x
        for k,r,z in rhs:
            result[k], rem = divmod(z-sum(r[j]*result[j] for j in extra), r[k])
            if rem:
                break
        else:
            yield result


def dot(row, vec):
    return sum(a*b for a,b in zip(row,vec))


def compatible(groups, start, constraints, diag):
    """Join the two halves on all residual equations at once."""
    sides, size = [[],[]], [1,1]
    for i in sorted(V, key=lambda j: -len(groups[j])):
        k = int(size[0] > size[1])
        sides[k].append(i)
        size[k] *= len(groups[i])

    def signatures(side, initial):
        sums = []
        for i in side:
            rows = [r[start[i]:start[i]+len(groups[i][0])] for r in constraints]
            sums.append([tuple(-dot(r,w) for r in rows) for w in groups[i]])
        for selection in product(*(range(len(groups[i])) for i in side)):
            sig = initial
            for table,k in zip(sums,selection):
                sig = add(sig,table[k])
            yield sig,selection

    left = defaultdict(list)
    for sig,x in signatures(sides[0], tuple(dot(row,diag) for row in constraints)):
        left[sig].append(x)
    for sig,y in signatures(sides[1], (0,)*len(constraints)):
        for x in left.get(tuple(-u for u in sig), ()):
            index = dict(zip(sides[0]+sides[1],x+y))
            yield diag+[-c for i in V for c in groups[i][index[i]]]


def matrices(word, count):
    t, f, ng = read(word)
    fixed, free, start, pivots, constraints = equations(f)
    extra = [e for e in f if t[e[0]][e[1]] == t[e[1]][e[0]] == 2]
    for values in product(range(3), repeat=len(extra)):
        z = dict(zip(extra,values))
        diag = [2*(t[i][j]+t[j][i]-z.get((i,j),0)) for i,j in f]
        groups = [choices(tuple(t[i][j] for j in ng[i]), tuple(t[j][i] for j in ng[i]),
                          tuple(z.get(pair(i,j),0) for j in ng[i])) for i in V]
        if not all(groups):
            continue
        for known in compatible(groups,start,constraints,diag):
            count['joined'] += 1
            for missing in complete(len(free),pivots,known):
                count['integer'] += 1
                g = [[0]*len(f) for _ in f]
                for (i,j),v in zip(fixed+free, known+missing):
                    g[i][j] = g[j][i] = v
                for row in g:
                    ensure(all(sum(row[j] for j,h in enumerate(f) if i in h) == 0 for i in V),
                           'line equation')
                if psd(g):
                    count['psd'] += 1
                    yield g


def main():
    totals = Counter()
    for n,row in enumerate(sys.stdin,1):
        word, need, *shape = row.split()
        t, f, ng = read(word)
        ensure(len(f) in (12,13,14) and len(shape) == 7, 'point record')
        for i in V:
            ensure(shape[i] == f'{6-len(ng[i])}{sum(t[i][j] for j in ng[i])}', 'line label')
        counts = Counter()
        for g in matrices(word, counts):
            upper = (g[i][j] for i,j in combinations_with_replacement(range(len(f)),2))
            print(n, word, need, *upper)
        print(n, counts['joined'], counts['integer'], counts['psd'], file=sys.stderr)
        totals.update(counts)
    print('total', totals['joined'], totals['integer'], totals['psd'], file=sys.stderr)


if __name__ == '__main__':
    main()
