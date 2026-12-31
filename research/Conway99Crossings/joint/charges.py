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


def ranges():
    count = 0
    for e in range(10):
        # A <= 2|F|*2, so Delta <= 2|F|.
        for delta in range(43-2*e):
            a = 42-2*e+delta
            if e >= 7 and a <= 34:
                continue
            for isolated in range(8):
                m = 7-isolated
                # K4 and K5 minus one edge both contain a four-clique.
                if 2*e > m*(m-1) or (m == 4 and e == 6) or (m == 5 and e >= 9):
                    continue
                # Discard all positive terms. At most delta marked lines
                # are touched and each unit of excess costs at most 4 more.
                loss = 36*min(isolated,delta) + 10*max(0,min(7,delta)-isolated)
                loss += 4*delta
                ensure(-3*loss >= 9+71*(28-a), 'range left unchecked',e,a,isolated)
                count += 1
    print('Omitted ranges:',count)


if __name__ == '__main__':
    edge_test()
    ranges()
