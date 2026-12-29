"""Typeset the 104-grid bound using the integer table read by both verifiers."""

from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT))
import grid104

spec = spec_from_file_location("grid_bounds_pdf", HERE.parent / "grids" / "build.py")
previous = module_from_spec(spec)
spec.loader.exec_module(previous)

art = previous.art
example, repetition = previous.example, previous.repetition
INK, SEA, RUST, QUIET = art.INK, art.SEA, art.RUST, art.QUIET
edge, node, label = art.edge, art.node, art.label


def conflict(work):
    """The forbidden use of q and the four forced positions in H."""
    c = art.figure(work, "conflict", 138)
    label(c, (56, 126), "X(f)", INK)
    label(c, (180, 126), "X(v)", INK)
    a, b, q, opposite = (22, 92), (90, 24), (146, 24), (214, 92)
    for x in (22, 146):
        c.setStrokeColor(art.RULE)
        c.setFillColor(art.MIST)
        c.roundRect(x-15, 9, 98, 98, 5, stroke=1, fill=1)
    for x, y in ((a,b), (b,q), (q,a)):
        edge(c, x, y, RUST, 1.8)
    c.setDash(4, 2)
    edge(c, q, opposite, SEA, 1.8)
    c.setDash()
    for xy in ((90, 92), (22, 24), (146, 92), (214, 24)):
        node(c, xy, "", QUIET, 4)
    for xy, t in ((a, "a"), (b, "b"), (q, "q")):
        node(c, xy, t, RUST, 10)
    node(c, opposite, "c", SEA, 10)
    # The third vertex z of qc lies outside X(v).
    h = {"q": (283, 44), "c": (283, 86), "z": (283, 126),
         "y": (357, 44), "u": (357, 126), "p": (456, 94)}
    for row in (44, 86, 126):
        edge(c, (283, row), (405, row), art.RULE)
    for col in (283, 357, 405):
        edge(c, (col, 44), (col, 126), art.RULE)
    edge(c, h["q"], h["z"], SEA, 1.8)
    edge(c, h["z"], h["u"], SEA, 1.8)
    edge(c, h["q"], h["y"], RUST, 1.8)
    edge(c, h["y"], h["u"], RUST, 1.8)
    edge(c, h["p"], h["u"], INK)
    for xy in ((357, 86), (405, 86), (405, 44), (405, 126)):
        node(c, xy, "", QUIET, 4, art.MIST)
    for tag, xy in h.items():
        node(c, xy, tag, RUST if tag in "yq" else (INK if tag=="p" else SEA), 10)
    label(c, (344, 14), "H", INK)
    c.save()


def allocation(work):
    """Two choices of targets in the four-pair example."""
    c = art.figure(work, "allocation", 132)
    for panel in (0,1):
        left = panel*240
        centre = (left+128, 67)
        for i, t in enumerate(("23","24","34")):
            xy = (left+30, 111-44*i)
            lost = panel == 1 and i == 0
            edge(c, xy, centre, RUST if lost else SEA, 1.6)
            node(c, xy, t, RUST if lost else SEA, 13, art.MIST if lost else None)
            label(c, (left+57, xy[1]+(1-i)*5+9), "7" if lost else "14",
                  RUST if lost else INK, 10)
        node(c, centre, "56", RUST, 14, art.MIST)
        label(c, (left+128, 94), 7 if panel else 0, RUST, 10)
        label(c, (left+190, 67), "= 42", INK, 14)
    c.save()


def mixed(work):
    """The crossing limits and contributions in an example with red lines."""
    c = art.figure(work, "mixed", 124)
    for panel in (0,1):
        x0 = 240*panel+56
        for i in range(3):
            label(c, (x0-43, 78-33*i), (4,4,6)[i], RUST if i==2 else INK)
            label(c, (x0+71*i, 108), (4,4,6)[i], RUST if i==2 else INK)
            for j in range(3):
                x, y = x0+71*j, 78-33*i
                r = int(i==2) + int(j==2)
                fill = (art.MIST, art.HexColor("#FBEEE8"), art.HexColor("#E6EBF1"))[r]
                c.setFillColor(fill)
                c.roundRect(x-30,y-12,60,24,4,fill=1,stroke=0)
                tags = (("k = 0", "k ≤ 4", "k ≤ 10"), ("-252", "242", "0"))
                label(c, (x,y), tags[panel][r], (SEA,RUST,INK)[r], 10)
    c.save()


def weights(work):
    table = grid104.weights()
    points, charges = grid104.check_points(table)
    grids = grid104.check_grids(table)
    if (len(charges), len(points), len(grids), points[0], grids[0]) != (41, 256, 446, 11361, 383):
        raise ValueError("histograms")
    links = {(0, 1), (0, 5), (1, 6)} | {(i, j) for i in (2, 3, 4) for j in (5, 6)}
    adj = [{j for j in range(7) if tuple(sorted((i, j))) in links} for i in range(7)]
    missing = set(grid104.PAIRS) - links
    if grid104.repetition_bound(adj, links, missing) != 42:
        raise ValueError("four eligible pairs")
    if (table[2, 2][6], table[2, 4][4], 265*9+13*20-28*5+42-18) != (18, 0, 2529):
        raise ValueError("point example")
    mixed_max = max(table[4, 6][k]+63*k for k in range(5))
    if (table[4, 4][0]-4*63, mixed_max, set(table[6, 6])) != (-252, 242, {0}):
        raise ValueError("mixed grid example")
    lines = []
    for (i, j), row in sorted(table.items()):
        entries = [rf"\key{{{i}, {j}}}"] + [f"${v}$" for v in row]
        lines.append(" & ".join(entries) + r" \\")
    lines.append(r"\bottomrule")
    (work / "weights.tex").write_text("\n".join(lines) + "\n", encoding="ascii")


if __name__ == "__main__":
    art.build_supplement(HERE, "conway-grid104-zh.pdf",
                         (example, repetition, conflict, allocation, mixed, weights), pages=10)
