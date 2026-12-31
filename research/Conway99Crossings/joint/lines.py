"""Enumerate triples of fibres compatible with the prescribed group edge counts.

A line state lists t_ij, t_ji, the diagonal count and the type of j for
each non-neighbour j. Types 0 and 1 are the low degrees, 2 denotes a
designated line and 3 denotes all other lines of degree at least two.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
import sys

from grams import V, ensure, pair, read
from capacity import diagonal_credit, fiber_value
from triads import grid_score


def mate_pairs(xs):
    if not xs:
        yield ()
        return
    for j in range(1,len(xs)):
        for rest in mate_pairs(xs[1:j]+xs[j+1:]):
            yield ((xs[0],xs[j]),)+rest


@cache
def mates(r):
    """Group every mate involution by its loops and edge multiplicities."""
    groups = defaultdict(list)
    slots = tuple(combinations_with_replacement(range(r),2))
    for edges in mate_pairs(tuple(range(2*r))):
        other = [None]*(2*r)
        counts = Counter()
        for h,k in edges:
            other[h], other[k] = k,h
            counts[h//2,k//2] += 1
        groups[tuple(counts[s] for s in slots)].append(tuple(other))
    return groups


def side(code, which, types, degrees, adjacent):
    """Score the source side using the remote mate pairs pulled back to it."""
    r = len(types)
    split = [j for j in range(r) if not code[which[j,j]]]
    force = [0,0]
    for edge,grid in zip(combinations(range(r),2),adjacent):
        if grid:
            for j in edge:
                if degrees[j] == 1:
                    force[0] += 7*code[which[edge]]
                if degrees[j] == 2:
                    force[1] += (4 if types[j] == 2 else 8)*code[which[edge]]
    total = 0
    for h in (0,1):
        low = sum(types[j] <= h for j in split)
        old = 4*int(low == 1 or len(split)-low == 1)
        if low == 1 and all(types[j] != 2 for j in split):
            old += 3+h
        total += max(old, force[h]-7-h)
    return total


def allowed(own, other, transfer, pi):
    """Read a remote fibre, with the inverse transfer on the C side."""
    for h,k in enumerate(own):
        if h > k:
            continue
        s = ((h^1) == k) + (other[transfer[h]] == transfer[k])
        a = (pi[h] == h) + (pi[k] == k)
        z = (pi[h] == k) + (pi[k] == h)
        if s+a+z > 2 or (z and s+a):
            return False
    return True


@cache
def options(state, between, degrees, adjacent, negative, detailed=False):
    r = len(state)
    types = [v[3] for v in state]
    # The first x names in each pair move. This just labels the endpoints.
    moving = tuple(2*j+k for j,(x,_,_,_) in enumerate(state) for k in range(x))
    slots = tuple(combinations_with_replacement(range(r),2))
    which = {e:k for k,e in enumerate(slots)}
    target = [0]*len(slots)
    for j,(_,y,_,_) in enumerate(state):
        target[which[j,j]] = 2-y
    for h,z in zip(combinations(range(r),2),between):
        target[which[h]] = z
    names = tuple(range(2*r))
    result = {}
    cache_bc = {}
    for images in permutations(moving):
        if any(i == j for i,j in zip(moving,images)):
            continue
        pi = list(names)
        for i,j in zip(moving,images):
            pi[i] = j
        if any((pi[2*j] == 2*j+1)+(pi[2*j+1] == 2*j) != z
               for j,(_,_,z,_) in enumerate(state)):
            continue
        rem = list(target)
        for i,k in zip(moving,images):
            if i//2 != k//2:
                rem[which[pair(i//2,k//2)]] -= 1
        if min(rem) < 0:
            continue
        key = tuple(rem)
        if key not in cache_bc:
            bc = []
            for u,first in mates(r).items():
                v = tuple(a-b for a,b in zip(rem,u))
                if v not in mates(r):
                    continue
                value = sum(side(code, which, types, degrees, adjacent)
                            for code in (u,v))
                bc.append((first, mates(r)[v], value))
            cache_bc[key] = bc
        inv = [pi.index(h) for h in names]
        for first,second,value in cache_bc[key]:
            for b,c in product(first,second):
                if not allowed(b,c,pi,pi) or not allowed(c,b,inv,pi):
                    continue
                ab_ac = sum(2-y for _,y,_,_ in state)
                across = sum(c[pi[h]] == pi[k] for h,k in enumerate(b) if h < k)
                e = 3*len(moving)-2*(ab_ac+across)
                ensure(e >= 0, 'line excess')
                # A positive fibre correction anywhere on a (2,4) line
                # requires E >= 4. For smaller E cancel a negative charge.
                adjusted = value + 22*int(negative and e < 4)
                if not detailed:
                    result[e] = min(result.get(e,adjusted),adjusted)
                    continue

                # Each name h in A indexes one B corner and one C corner.
                # Record the labels of the mate and the opposite neighbour.
                def four(j):
                    rows = []
                    for h in (2*j,2*j+1):
                        rows.append(tuple(sorted((b[h]//2,pi[h]//2))))
                        rows.append(tuple(sorted((c[h]//2,inv[h]//2))))
                    return tuple(sorted(rows))

                key = tuple(four(j) for j in range(r))
                price = 20*e + adjusted
                result[key] = min(result.get(key,price),price)
    return result


def bounds(word, upper, need):
    t, f, ng = read(word)
    ensure(len(upper) == len(f)*(len(f)+1)//2, 'matrix length')
    g = {}
    for (e,h),z in zip(combinations_with_replacement(f,2),upper):
        g[e,h] = g[h,e] = z
    shape = [(6-len(ng[i]),sum(t[i][j] for j in ng[i])) for i in V]
    kind = [d if d < 2 else 2 if d == 2 and a > 4 else 3 for d,a in shape]
    partial = {0:0}
    descriptions, minima = [], []
    for i in V:
        state = []
        for j in ng[i]:
            x,y = t[i][j], t[j][i]
            diag = g[pair(i,j),pair(i,j)]
            ensure(diag in (4,6,8), 'diagonal')
            state.append((x,y,x+y-diag//2,kind[j]))
        between = tuple(-g[pair(i,j),pair(i,k)] for j,k in combinations(ng[i],2))
        degrees = tuple(shape[j][0] for j in ng[i])
        adjacent = tuple(k not in ng[j] for j,k in combinations(ng[i],2))
        negative = shape[i] == (2,4) and any((x,y) == (2,1) for x,y,z,k in state)
        args = (tuple(state),between,degrees,adjacent,negative)
        values = options(*args)
        if not values:
            return None
        descriptions.append(args)
        minima.append(min(20*e+v for e,v in values.items()))
        combined = {}
        for a,u in partial.items():
            for b,v in values.items():
                combined[a+b] = min(combined.get(a+b,u+v),u+v)
        partial = combined

    extra = max((sum(shape[i][0] > 0 for i in h)
                 for h in combinations([i for i in V if shape[i][1] == 2],3)
                 if all(j in ng[i] for i,j in combinations(h,2))), default=0)
    main = min(20*e+v+(2*extra if not e else 0) for e,v in partial.items())
    sets = list(map(set,ng))
    constant = (11*(fiber_value(shape,sets,t)//4)
                + 8*diagonal_credit(sets,t) + grid_score(shape,sets))
    if 3*(main+constant) >= need:
        return []

    # In a strict counterexample the total extra cost, even dropping 2J,
    # cannot exceed room. Ignore compatibility between the seven lines.
    room = (need-1)//3 - constant - sum(minima)
    ensure(room >= 0, 'negative slack')
    record = []
    for i,args in enumerate(descriptions):
        variants = options(*args,detailed=True)
        ensure(min(variants.values()) == minima[i], 'line minimum')
        ids = [f.index(pair(i,j)) for j in ng[i]]
        for j in range(len(ids)):
            patterns = {k[j] for k,c in variants.items() if c <= minima[i]+room}
            record.append(len(patterns))
            for pattern in sorted(patterns):
                record.extend(ids[h] for two in pattern for h in two)
    return record


def main():
    count = Counter()
    for row in sys.stdin:
        n,word,need,*numbers = row.split()
        upper = list(map(int,numbers))
        record = bounds(word,upper,int(need))
        if record is None:
            count['impossible'] += 1
        elif not record:
            count['enough'] += 1
        else:
            count['test'] += 1
            print(n,word,*upper,*record)
    print('line tests:', *(count[key] for key in ('impossible','enough','test')), file=sys.stderr)


if __name__ == '__main__':
    main()
