"""Re-evaluate the local bound of triads.md with an odd-line correction.

Use the earlier integer inequalities unchanged. Only unresolved labelled
tables pass to the new line and first-moment enumeration.
"""
from collections import Counter
from contextlib import redirect_stdout
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from bridges import singles
from capacity import check_arrows
from odd import alternating_square
from oriented import exclusions
from deficits import assignments, complements, line_bound, vector_test
from excess import charge
from four import has_four
from triads import evaluator
from verify import ensure

SLOPE, OFFSET, V0, V2 = 38, 76, 18, 5
V = tuple(range(7))
PAIRS = tuple(combinations(V, 2))
SQUARES = ROOT / 'density' / 'linebudget' / 'cases.txt'


def mask(edges):
    return sum(1 << PAIRS.index(tuple(sorted(h))) for h in edges)


@cache
def forbidden_masks():
    masks = set()
    words = SQUARES.read_text(encoding='ascii').splitlines()
    ensure(len(set(words)) == 26, 'square exclusions')
    for word in words:
        edges = tuple((int(i), int(j)) for i,j in zip(word[::2],word[1::2]))
        masks.update(mask((p[i], p[j]) for i,j in edges) for p in permutations(V))
    return masks


@cache
def groups(d):
    graphs = []
    for edges in complements(d):
        if has_four(frozenset(edges)):
            continue
        ng = [set() for _ in V]
        for i, j in edges:
            ng[i].add(j)
            ng[j].add(i)
        # double_hits.md, section 3
        if any(d[i] == d[j] == 4 and ng[i] & ng[j] for i, j in edges):
            continue
        if len(edges) >= 13:
            present = frozenset(PAIRS) - frozenset(edges)
            banned = forbidden_masks()
            if mask(present) in banned or any(mask(sub) in banned for sub in combinations(present,7)):
                continue
        graphs.append((edges, ng))
    return graphs


def label(t, ng, p):
    return ''.join(f'{t[i][j]}{t[j][i]}' if j in ng[i] else '--'
                   for i, j in combinations(p, 2))


@cache
def actions(shape):
    parts = [permutations(i for i in V if shape[i] == q) for q in sorted(set(shape))]
    return tuple(sum(u, ()) for u in product(*parts))


def shapes(d):
    options = [combinations_with_replacement([v for v in range(13-2*q) if v != 1], d.count(q))
               for q in sorted(set(d))]
    for block in product(*options):
        a = sum(block, ())
        if 42-sum(d) <= sum(a) <= 32:
            yield a


def rough(d, a, h):
    active = [a[i] for i in V if d[i] <= h]
    return max(0, 2*max(active, default=0)-sum(active))


def scan():
    # The complete table is verified by triads.py. No lookup is needed
    # outside its domain. Negative entries here are never extrapolated.
    old = {}
    for line in (ROOT / 'triads' / 'bound_shapes.txt').read_text(encoding='ascii').splitlines():
        *tags, c = line.split()
        shape = tuple((int(x),int(y)) for x,y in tags)
        old[shape] = None if c == '-' else int(c)
    ensure(len(old) == 838, 'shape census')
    with redirect_stdout(sys.stderr):
        old.update(exclusions() | alternating_square() | check_arrows())
    evaluate = evaluator(Counter())
    totals = Counter()
    pending = {}
    for d in combinations_with_replacement(range(5), 7):
        e = sum(d)//2
        if sum(d) not in (14,16,18) or (e == 9 and d[0]) or not groups(d):
            continue
        m = comb(e,2)-sum(comb(i,2) for i in d)
        totals['graphs',e] += len(groups(d))
        for a in shapes(d):
            totals['shapes',e] += 1
            shape = tuple(zip(d,a))
            previous = old.get(shape, -2*comb(d.count(4),2))
            if previous is None:
                continue
            delta = sum(a)-42+2*e
            weights = [V0 if i == 0 and x == 3 else V2 if i == 2 and x == 3 else 0
                       for i,x in shape]
            top = OFFSET + SLOPE*(28-sum(a)) - 3*sum(weights)
            need = top + 9*sum(sorted(weights,reverse=True)[:delta])
            # A (2,6) line costs at most 26, and at most 13 per unit
            # of its incident excess. All incident excesses sum to 2*delta.
            need += 78*min(shape.count((2,6)),delta)
            if need <= 0:
                continue
            hits = sum(min(2,i)*x for i,x in shape)
            u = sum(max(0,x-4) for i,x in shape if i == 2)
            base = 64*m - 316*e + 2413 + 30*delta - 16*hits + 8*u
            basic = 20*max(sum(charge(6-i,x) for i,x in shape), 2*delta)
            basic -= 22*min(shape.count((2,4)), delta)
            factor = 4 if u else 7
            lower = basic + factor*sum(rough(d,a,h) for h in range(2))
            if e == 7:
                lower -= 2*comb(d.count(4),2)
            if 3*(base+max(previous,lower)) >= need:
                continue
            for edges, ng in groups(d):
                if any(a[i] < sum((a[j] < 4) + (a[j] == 0) for j in ng[i]) for i in V):
                    continue
                bound = basic + factor*sum(singles(d,ng,a,h) for h in range(2))
                if e == 7:
                    bound -= 2*comb(d.count(4),2)
                if 3*(base+bound) >= need:
                    continue
                totals['assignments',e] += 1
                for t in assignments(edges,d,a):
                    totals['tables',e] += 1
                    costs = [line_bound(d[i],a[i],[(t[i][j],t[j][i]) for j in ng[i]]) for i in V]
                    if None in costs or not vector_test(edges,ng,a,t):
                        continue
                    k = evaluate(shape,ng,t,costs)
                    touched = sum(weights[i] for i in V
                                  if any(t[i][j]+t[j][i] > 2 for j in ng[i]))
                    shift = 0
                    for i in V:
                        if shape[i] == (2,6):
                            ell = sum(t[i][j]+t[j][i]-2 for j in ng[i])
                            if ell:
                                shift -= 7 if ell == 1 else 26
                            elif costs[i] > 0:
                                shift += 13
                    cut = top + 9*touched - 3*shift
                    if k is None or 3*(base+max(previous,bound,k)) >= cut:
                        continue
                    totals['low',e] += 1
                    key = min(label(t,ng,p) for p in actions(shape))
                    value = (shape, cut-3*base)
                    ensure(pending.setdefault(key,value) == value, 'inconsistent relabelling')
    for e in (7,8,9):
        print(e, *(totals[x,e] for x in ('graphs','shapes','assignments','tables','low')),
              sum(s.count('-') == 2*e for s in pending), file=sys.stderr)
    for word,(shape,shortfall) in sorted(pending.items()):
        print(word, shortfall, *(f'{u}{v}' for u,v in shape))


if __name__ == '__main__':
    scan()
