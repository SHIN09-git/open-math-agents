"""Build the second Chinese Conway supplement. See README.md for prerequisites."""

from collections import Counter
from itertools import combinations
from math import factorial, prod
from pathlib import Path
from importlib.util import module_from_spec, spec_from_file_location
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT))
from double_hits import check

spec = spec_from_file_location("four_lines_pdf", HERE.parent / "four" / "build.py")
art = module_from_spec(spec)
spec.loader.exec_module(art)

INK, SEA, RUST, QUIET = art.INK, art.SEA, art.RUST, art.QUIET
edge, node, label = art.edge, art.node, art.label


def example(work):
    c = art.figure(work, "example", 140)
    cells = [[(48+72*j, 112-46*i) for j in range(3)] for i in range(3)]
    for i in range(3):
        row = cells[i]
        first, middle, last = (line[i] for line in cells)
        tone = RUST if i == 0 else SEA
        edge(c, row[0], row[2], tone)
        dy = 23 if i == 0 else -19
        c.bezier(*row[0], 78, row[0][1]+dy, 159, row[0][1]+dy, *row[2])
        edge(c, first, last, tone)
        dx = -27 if i == 0 else 27
        c.bezier(*first, first[0]+dx, 89, middle[0]+dx, 42, *last)
    for i, row in enumerate(cells):
        for j, xy in enumerate(row):
            if i == j == 0:
                node(c, xy, "p", RUST, 10)
            elif i*j == 0:
                node(c, xy, ("b" if i else "a") + str(i+j-1), INK, 10)
            else:
                node(c, xy, f"{j-1}{i-1}", SEA, 11, art.MIST)

    # A genuine equality case of the local inequality with e=9.
    pts = [(320, 120), (400, 120), (360, 85), (360, 50),
           (360, 15), (267, 52), (453, 52)]
    links = {(0, 1), (0, 5), (1, 6)} | {(i, j) for i in (2, 3, 4) for j in (5, 6)}
    adj = [{j for j in range(7) if tuple(sorted((i, j))) in links} for i in range(7)]
    degrees = [len(neighbours) for neighbours in adj]
    c_pairs = sum(len(adj[i] & adj[j]) >= 2 for i, j in combinations(range(7), 2)
                  if (i, j) not in links)
    if degrees != [2]*5+[4]*2 or len(links) != 9 or c_pairs != 4:
        raise ValueError("point graph in Figure 1")
    for i, j in sorted(links):
        edge(c, pts[i], pts[j], RUST if (i,j) == (0,1) else SEA, 1.8)
    for i, xy in enumerate(pts):
        node(c, xy, i, RUST if i < 2 else INK, 10)
    c.save()


def splits(work):
    c = art.figure(work, "splits", 100)
    for j, (a, b) in enumerate(((3, 5), (3, 12))):
        # In the first panel the two endpoint choices have one common corner.
        for row, (tag, mask) in enumerate((("i", a), ("j", b))):
            y = 58 - row*37
            col = SEA if row == 0 else RUST
            label(c, (240*j+25, y), tag, col)
            for k in range(4):
                x = 240*j+62+44*k
                if row == 0:
                    label(c, (x, 87), f"x{k}", INK, 10)
                selected = (mask >> k) & 1
                c.setStrokeColor(col if selected else art.RULE)
                c.setFillColor(col if selected else art.MIST)
                c.roundRect(x-18, y-12, 36, 24, 4, fill=1, stroke=1)
                label(c, (x, y), selected, art.HexColor("#FFFFFF") if selected else QUIET)
    c.save()


def repetition(work):
    c = art.figure(work, "repetition", 122)
    q, s, r, t = (120, 106), (52, 61), (120, 16), (188, 61)
    for xy, letter, offset in ((s, "I", -40), (t, "J", 40)):
        edge(c, q, xy, SEA, 1.8)
        edge(c, r, xy, INK, 1.6)
        label(c, (120+offset, 99), letter, SEA, 10)
    for xy, tag, tone in ((q, "q", RUST), (s, "s", SEA), (t, "t", SEA), (r, "r", INK)):
        node(c, xy, tag, tone, 11)
    # Label the four positions in the corner array. Draw only triangle T.
    a, b, q = (302, 68), (379, 20), (447, 108)
    label(c, (302, 111), "v0", SEA, 10)
    label(c, (379, 111), "v1", SEA, 10)
    label(c, (269, 68), "u0", SEA, 10)
    label(c, (269, 20), "u1", SEA, 10)
    for start, end in ((a, b), (a, q), (b, q)):
        edge(c, start, end, RUST, 1.6)
    node(c, (379, 68), "01", QUIET, 10, art.MIST)
    node(c, (302, 20), "10", QUIET, 10, art.MIST)
    for pos, value in ((a,"a"), (b,"b"), (q,"q")):
        node(c, pos, value, RUST, 10)
    c.save()


def nine(work):
    data = check()
    counts = Counter()
    lines = []
    for e, degrees, k, total, kept, best, tight in data:
        labellings = factorial(7) // prod(factorial(n) for n in Counter(degrees).values())
        counts[e] += tight * labellings
        lines.append(f"{e} & {degrees} & {k} & {total} & {kept} & {best} & {tight}" + r" \\")
    if (len(lines), sum(x[3] for x in data), sum(x[4] for x in data),
            counts[9], counts[10], counts[11]) != (9, 1837, 1800, 4200, 10080, 0):
        raise ValueError("seven-vertex table")
    lines.append(r"\bottomrule")
    (work / "nine.tex").write_text("\n".join(lines) + "\n", encoding="ascii")


if __name__ == "__main__":
    art.build_supplement(HERE, "conway-grid-bounds-zh.pdf",
                         (example, splits, repetition, nine))
