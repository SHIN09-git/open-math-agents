"""Exact local enumeration; no third-party dependencies."""
from collections import Counter
from itertools import combinations, product


SAME = (874767,542194,311919,128842,-21801,-143966,-238713,-306326,-346881,-360398)
OTHER = (593863,466926,291751,123438,-23249,-144354,-238817,-306354,-346889,-360402)
LIMIT = 3243600
DENOMINATOR = 8757720
VERTICES = tuple(range(36))
NBR = [frozenset((18*(i//18)+(i+1)%18,18*(i//18)+(i-1)%18,(i+18)%36)) for i in VERTICES]


def coefficient(i, j):
    d = abs(i % 18 - j % 18)
    return (SAME if i // 18 == j // 18 else OTHER)[min(d,18-d)]


U = [[coefficient(i, j) for j in VERTICES] for i in VERTICES]


def energy(s):
    return len(s) * SAME[0] + 2 * sum(U[i][j] for i, j in combinations(s, 2))


def largest_empty_run(row):
    columns = sorted({i % 18 for i in row})
    consecutive = zip(columns, columns[1:] + [columns[0] + 18])
    return max(right - left - 1 for left, right in consecutive)


def check_inverse():
    for i,j in product(VERTICES, repeat=2):
        entry = 27*U[i][j] - 9*sum(U[a][j] for a in NBR[i]) + sum(row[j] for row in U)
        assert entry == DENOMINATOR*(i==j)


def colorings():
    """Every vertex has precisely one neighbor of each color in the prism."""
    symmetries = [
        [18*((i//18+swap)%2)+(offset+direction*(i%18))%18 for i in VERTICES]
        for swap, direction, offset in product(range(2),(-1,1),range(18))]

    def canonical(c):
        def rename(g):
            names = {}
            return tuple(names.setdefault(c[i],len(names)) for i in g)
        return min(map(rename, symmetries))

    found = set()
    for u,v,w,x in product(range(3), repeat=4):
        a,b = [u,v],[w,x]
        for i in range(1,17):
            if a[i-1]==b[i] or b[i-1]==a[i]:
                break
            a.append(3-a[i-1]-b[i])
            b.append(3-b[i-1]-a[i])
        if len(a)!=18:
            continue
        c = a+b
        if all(len({c[j] for j in n})==3 for n in NBR):
            found.add(canonical(c))
    return sorted(found)


def case_colors(case):
    top,bottom = {"A":("001122","122001"),"B":("001221","221001")}[case]
    return tuple(map(int,top*3+bottom*3))


def local_data(c):
    # Known common neighbors comprise the three triangle vertices and the 36 prism vertices.
    quota = {(i,j): 2-int(j in NBR[i])-int(c[i]==c[j])-len(NBR[i]&NBR[j])
             for i,j in combinations(VERTICES,2)}
    assert all(v >= 0 for v in quota.values())
    pairs = [[p for p,q in quota.items() if q>0 and c[p[0]]==k==c[p[1]]]
             for k in range(3)]
    assert all(len(p)==60 for p in pairs)
    return quota,pairs


def local_rows(c):
    quota,choices = local_data(c)
    near_masks = [sum(1<<i for i in n) for n in NBR]
    for p,q,r in product(*choices):
        row = tuple(sorted(p+q+r))
        if any(quota[pair]==0 for pair in combinations(row,2)):
            continue
        mask = sum(1<<i for i in row)
        # Common neighbors of the far point and each near point within the prism.
        if any((mask & m).bit_count() + ((mask>>i)&1)>2 for i,m in enumerate(near_masks)):
            continue
        yield row


def run():
    check_inverse()
    shapes = colorings()
    assert shapes == [case_colors("A"), case_colors("B"), (0, 1, 2) * 12]
    print("color representatives", [("".join(map(str, c[:6])), "".join(map(str, c[18:24]))) for c in shapes])
    expected = {"A": (69264, 55062, 28728), "B": (63360, 51984, 28416)}
    for case in ("A", "B"):
        counts = Counter()
        for row in local_rows(case_colors(case)):
            counts["local"] += 1
            gap = largest_empty_run(row)
            if gap <= 6:
                counts["seven_column_cover"] += 1
            if energy(row) <= LIMIT:
                assert gap <= 6
                counts["matrix_bound"] += 1
                counts["largest_surviving_gap"] = max(counts["largest_surviving_gap"], gap)
        assert (counts["local"], counts["seven_column_cover"], counts["matrix_bound"]) == expected[case]
        print(case, dict(counts))

    strip = list(range(11)) + list(range(18, 29))
    best = min((energy(row), row) for row in combinations(strip, 6))
    assert best == (3329890, (0, 3, 10, 18, 24, 28))
    print("minimum on an eleven-column strip", best)


if __name__=="__main__":
    run()
