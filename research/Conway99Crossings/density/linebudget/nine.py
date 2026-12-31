"""Stream all nine-grid cases exceeding TARGET to stdout, census to stderr."""
import sys

from charges import CAPS, FEES, TARGET, UNIT, Point, nine, PAIRS, V, require
from audit import parse
from verify import Base, gram_matrices


def cases(code):
    graph = parse(code)
    point = Point(graph)
    require(point.o == 6 and point.d.count(0) == 1, "expected isolate 6")
    missing = [e for e in PAIRS if e not in graph]
    base = []
    for i in V:
        def bonus(row, i=i):
            w = point.cap(i, sum(row), row[6])
            # A missing triple is impossible. Zero here is just an upper
            # allowance for indexing, the final flag lookup rejects it.
            return 0 if w is None else w

        base.append(Base(point.adj, i, price=point.price(i), bonus=bonus))
    order = sorted(V, key=lambda i: len(base[i].labels))
    start = -8*UNIT*point.cross
    loops = [None]*7
    high = []
    total = 0

    def complete(score):
        # Both directions of every non-edge are now known.
        flag = [0]*7
        mark = [0]*7
        word = []
        for i, j in missing:
            x, y = loops[i][j], loops[j][i]
            h = inner[i, j]-x-y
            require(h >= 0 and (not h or not x+y), "inconsistent sides")
            flag[i] += 100*x+10*y+h
            flag[j] += 100*y+10*x+h
            if j == 6:
                mark[i] = 100*x+10*y+h
            word.extend((str(x), str(y)))
        for i, d in enumerate(point.d):
            if d < 2:
                continue
            charge = FEES.get((d, 1000*flag[i]+mark[i]))
            if charge is None:
                return
            score += charge-CAPS[d, sum(loops[i]), loops[i][6]]
        if score > TARGET:
            data = tuple(gram[index[e]][index[f]]
                         for k, e in enumerate(missing) for f in missing[k:])
            high.append((score, "".join(word), data))

    def combine(score, remaining, slot):
        if slot == 7:
            complete(score)
            return
        i, live, top = options[slot]
        remaining -= top
        for v, row in base[i].distinct(live, TARGET-score-remaining):
            if all(row[j]+loops[j][i] in (0, inner.get((min(i,j), max(i,j)), 0))
                   for j, _, _ in options[:slot]):
                loops[i] = row
                combine(score+v, remaining, slot+1)

    for columns, gram in gram_matrices(graph):
        total += 1
        upper = sum(b.limit for b in base)
        options = []
        for i in order:
            live = base[i].choices(columns, gram)
            if not live:
                break
            top = base[i].records[live.bit_length()-1][0]
            upper += top-base[i].limit
            if start+upper <= TARGET:
                break
            options.append((i, live, top))
        else:
            inner = {e: (8-gram[k][k])//2 for k, e in enumerate(columns)}
            index = {e: k for k, e in enumerate(columns)}
            combine(start, upper, 0)
    return total, sorted(high)


def main():
    codes = nine()
    require(len(codes) == 10, "wrong graph census")
    for i, code in enumerate(codes):
        if len(sys.argv) > 1 and i not in map(int, sys.argv[1:]):
            continue
        n, above = cases(code)
        for score, word, gram in above:
            print(code, score, word, *gram)
        print(code, n, len(above), file=sys.stderr, flush=True)


if __name__ == "__main__":
    main()
