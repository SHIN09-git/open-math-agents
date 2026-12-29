"""Build the ten-page Chinese note on the last four tables and the grid bound."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import sys

from reportlab import __file__ as reportlab_file
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas

HERE = Path(__file__).resolve().parent
NINE = HERE.parents[1] / "density" / "nine"
sys.path.insert(0, str(NINE))


def load(name, path):
    spec = spec_from_file_location(name, path)
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


art = load("note_art", HERE.parent / "four" / "build.py")
proof = load("block_certificate", NINE / "four.py")
sign = load("sign_certificate", NINE / "endpoints.py")
INK, SEA, RUST, QUIET, RULE, MIST = art.INK, art.SEA, art.RUST, art.QUIET, art.RULE, art.MIST
edge, label, node = art.edge, art.label, art.node


def sheet(work, name, height):
    font = Path(reportlab_file).parent / "fonts" / "VeraBd.ttf"
    pdfmetrics.registerFont(TTFont("VeraBold", str(font)))
    c = canvas.Canvas(str(work / (name + ".pdf")), pagesize=(480, height),
                      invariant=True, initialFontName="VeraBold")
    c.setTitle(name)
    return c


def graphs(work):
    c = art.figure(work, "graphs", 155)
    # Show all three edges of every row and column of the rook graph.
    grid = [[(50 + 70*j, 124 - 47*i) for j in range(3)] for i in range(3)]
    for seq in (grid, list(zip(*grid))):
        for j, (u, _, v) in enumerate(seq):
            edge(c, u, v, INK if j == 0 else SEA, 1.45)
            if u[1] == v[1]:
                y = u[1] + (25 if j == 0 else -22)
                c.bezier(*u, 82, y, 158, y, *v)
            else:
                x = u[0] + (-29 if j == 0 else 29)
                c.bezier(*u, x, 103, x, 51, *v)
    for i, row in enumerate(grid):
        for j, xy in enumerate(row):
            if i == j == 0:
                node(c, xy, "p", RUST, 10)
            elif not i or not j:
                node(c, xy, ("a" if not i else "b") + str(i+j-1), INK, 11)
            else:
                node(c, xy, f"{j-1}{i-1}", SEA, 11, MIST)

    # Mirror positions display the three transpositions on the labels.
    xy = [(278, 135), (442, 135), (315, 96), (405, 96),
          (278, 22), (442, 22), (360, 36)]
    for k in range(0, len(proof.GRAPH), 2):
        i, j = map(int, proof.GRAPH[k:k+2])
        edge(c, xy[i], xy[j], SEA if j == 6 else INK, 1.55)
    for i, pos in enumerate(xy):
        node(c, pos, i, RUST if i == 6 else SEA, 10, MIST if i != 6 else None)
    c.save()


def matrix(c, mid, bottom, code, step, color):
    """Display the actual bit at each row and column of a block."""
    x0 = mid - 2*step
    for i, digit in enumerate(code):
        for j in range(4):
            x = x0 + step*j
            y = bottom + step*(3-i)
            value = (int(digit, 16) >> j) & 1
            c.setStrokeColor(RULE)
            c.setLineWidth(.48)
            c.setFillColor(color if value else MIST)
            c.rect(x, y, step, step, fill=1, stroke=1)
            label(c, (x+step/2, y+step/2), value,
                  art.HexColor("#FFFFFF") if value else QUIET, step*.65)
    label(c, (mid, bottom-13), code, color, 11)


def choices(work):
    for index, name in [(0, "pairone"), (2, "pairthree")]:
        first, _, live, second, tried = proof.PLAN[index]
        c = sheet(work, name, 133)
        edge(c, (191, 6), (191, 127), RULE, .7)
        for text, codes, left, width, color in (
                (first, live.split(), 4, 183, SEA), (second, tried.split(), 198, 278, RUST)):
            label(c, (left + width/2, 119), text, INK, 12)
            for n, code in enumerate(codes):
                matrix(c, left + width*(n+.5)/len(codes), 26, code, 15, color)
        c.save()


def tables(work):
    # Reconstruct the two representatives with their input order preserved.
    source = NINE / "four58.txt"
    tables = proof.read_tables(source)
    for j in (0, 2):
        if proof.image(tables[j][0]) != tables[j+1][0]:
            raise ValueError("wrong image under the label permutation")
    raw = [line.split()[-1] for line in source.read_text("ascii").splitlines()]
    pair = [f"{i}{j}" for i, j in proof.PAIRS]
    diff = [e for e in range(21) if raw[0][44*e:44*e+44] != raw[2][44*e:44*e+44]]
    if [pair[e] for e in diff] != ["02", "13", "15", "45"]:
        raise ValueError("different replacement groups")
    for index, groups in [(0, range(21)), (2, diff)]:
        output = []
        for e in groups:
            rows = [raw[index][44*e+11*i:44*e+11*i+11] for i in range(4)]
            tag = (r"\textcolor{rust}{" + pair[e] + "}") if e in diff else pair[e]
            output.append(" & ".join([tag, *rows]) + r" \\")
        (work / f"table{index+1}.tex").write_text("\n".join(output)+"\n", encoding="ascii")

    census = (NINE / "all75.txt").read_text("ascii").splitlines()
    rows = [r.split() for r in census[1:-1]]
    if [int(r[0]) for r in rows] != list(range(75)) or rows[58][1] != proof.GRAPH:
        raise ValueError("census or graph index")
    totals = [sum(int(r[j]) for r in rows) for j in range(2, 11)]
    if ["Total", "75", *map(str, totals)] != census[-1].split():
        raise ValueError("census totals")
    if [(r[0], r[10]) for r in rows if int(r[10])] != [("11", "2113"), ("58", "1041")]:
        raise ValueError("unexpected preliminary survivors")
    lines = []
    for label0, i in (("first", 0), ("reps", 1), ("live", 2), ("paths", 3),
                      ("single", 4), ("blocks", 5), ("opened", 6), ("rows", 7), ("rare", 8)):
        lines.append(r"\newcommand{\num" + label0 + "}{" + f"{totals[i]:,}" + "}")
    (work / "counts.tex").write_text("\n".join(lines)+"\n", encoding="ascii")


def partitions(work):
    c = sheet(work, "partitions", 103)
    for x in (160, 320):
        edge(c, (x, 3), (x, 100), RULE, .6)
    for partner in (1, 2, 3):
        x = 80 + 160*(partner-1)
        pts = [(x-34, 82), (x+34, 82), (x-34, 36), (x+34, 36)]
        left, right = (i for i in (1, 2, 3) if i != partner)
        edge(c, pts[left], pts[right], RUST, 2)
        if partner == 3:
            edge(c, pts[0], pts[partner], art.HexColor("#FFFFFF"), 6)
        edge(c, pts[0], pts[partner], SEA, 2)
        for j, pos in enumerate(pts):
            same = j in (0, partner)
            node(c, pos, j, SEA if same else RUST, 10, MIST if same else None)
        label(c, (x, 8), f"0{partner}  |  {left}{right}", INK, 11)
    c.save()


def endpoint_table(work):
    # Recompute the breakdown by partner, including the joint row tests.
    rows = []
    for k, table in enumerate(sign.inputs(), 1):
        if len(set(table[sign.SHARED])) != 4:
            raise ValueError("shared group contains duplicate rows")
        values = [tuple(map(sign.pack, block)) for block in table]
        base = sign.reduce_rows(sign.initial(table), values)
        if base is None:
            raise ValueError("unexpected rejection before the sign test")
        active = []
        for label0 in (4, 5):
            count, options = sign.signings(table, values, label0, False)
            live = [s for s in options if sign.reduce_rows(base, values, s) is not None]
            active.append(live)
            partners = [sign.partition(s) for s in live]
            row = [k, label0, count, len(options), len(live), *(partners.count(i) for i in (1, 2, 3))]
            rows.append(" & ".join(map(str, row)) + r" \\")
        trials = 0
        for y in active[0]:
            for z in active[1]:
                if sign.partition(y) != sign.partition(z):
                    trials += 1
                    if sign.reduce_rows(base, values, y, z) is not None:
                        raise ValueError("a sign pair survived")
        if trials != (60 if k <= 2 else 0):
            raise ValueError("unexpected number of compatible pairs")
    (work / "signs.tex").write_text("\n".join(rows)+"\n", encoding="ascii")


PREPARE = (graphs, choices, tables, partitions, endpoint_table)
if __name__ == "__main__":
    art.build_supplement(HERE, "conway-grid99-zh.pdf", PREPARE, pages=10)
