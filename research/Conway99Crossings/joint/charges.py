"""Local arithmetic for the extra loss and for the omitted point ranges."""
from itertools import product

from points import ensure


def edge_test():
    # An end of the bridge edge is described by its degree, designation,
    # and whether the partner label on this side is adjacent in D.
    ends = [(d,u,b) for d,u,b in product(range(5),range(2),range(2))
            if (not u or d == 2) and b <= d]
    count = 0
    for l,r in product(ends,repeat=2):
        sides = (l,r)
        for c in range(1+min(2,l[0]-l[2],r[0]-r[2])):
            # Charge every possible marked side, even when such a choice
            # is not realized by the triangle construction.
            marks = sum(c == 0 and d > 0 and not u for d,u,b in sides)
            cost = marks
            for h in (0,1):
                high = [(d,u,b) for d,u,b in sides if d > h]
                forced = sum(4 if u else 7+h for d,u,b in high if d == h+1 and b)
                pay = (4 if high[0][1] else 7+h) if len(high) == 1 else forced
                ensure(pay >= forced, 'bridge coverage')
                cost += pay
            allowance = sum((8-4*u)*(min(d,2)-c) for d,u,b in sides)
            ensure(cost <= allowance, 'loss at a line pair')
            count += 1
    print('Bridge checks:',count)


def transfers():
    # At a point with ell=0 it is safe to use the largest potential
    # bonus when E is positive. This covers every choice of line bound.
    count = 0
    for amounts in product(range(9),repeat=3):
        if sum(amounts) % 2:
            continue
        total = sum(-26 if a >= 2 else -7 if a == 1 else 13 if sum(amounts) else 0
                    for a in amounts)
        ensure(total <= 0, 'positive line total')
        count += 1
    print('Even-excess triples:',count)


if __name__ == '__main__':
    edge_test()
    transfers()
