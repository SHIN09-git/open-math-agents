"""Typeset the 105-grid bound using the integer table read by both verifiers."""

from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT))
import grid105

spec = spec_from_file_location("grid_bounds_pdf", HERE.parent / "grids" / "build.py")
previous = module_from_spec(spec)
spec.loader.exec_module(previous)

art = previous.art
example, repetition = previous.example, previous.repetition
INK, SEA, RUST, QUIET = art.INK, art.SEA, art.RUST, art.QUIET
edge, node, label = art.edge, art.node, art.label


def matching(work):
    c = art.figure(work, "matching", 113)
    for panel, permutation in enumerate([(1, 2, 0, 4, 3, 5), (0, 1, 3, 2, 4, 5)]):
        mid = 120 + 240*panel
        xx = [mid+33*(i-2.5) for i in range(6)]
        for y in (95, 40):
            for j, tone in ((0, SEA), (3, RUST)):
                edge(c, (xx[j], y), (xx[j+2], y), tone, 1.4)
        a = sum(j < 3 for j in permutation[:3])
        for i, j in enumerate(permutation):
            same_sign = (i < 3) == (j < 3)
            edge(c, (xx[i], 95), (xx[j], 40), QUIET if same_sign else RUST, 1.5)
        for y in (95, 40):
            for j, x in enumerate(xx):
                node(c, (x, y), "+" if j < 3 else "-", SEA if j < 3 else RUST, 10)
        label(c, (mid, 11), f"a = {a}       |cos| = 1/{12 // abs(4*a-6)}", INK)
    c.save()


def columns(work):
    c = art.figure(work, "columns", 117)
    for panel in range(2):
        mid = 120 + 240*panel
        left = mid - 71
        rows = (2, 2, 2) if panel == 0 else (4, 4, 6)
        cols = (4, 4, 6) if panel == 0 else (2, 2, 2)
        for i, d in enumerate(rows):
            y = 76-31*i
            edge(c, (left, y), (left+142, y), art.RULE, 1.1)
            label(c, (left-26, y), d, RUST if d == 6 else QUIET, 11)
        for j, d in enumerate(cols):
            x = left+71*j
            label(c, (x, 104), d, RUST if d == 6 else QUIET, 11)
            tone = SEA if j == 1 else art.RULE
            edge(c, (x, 76), (x, 14), tone, 2)
            for i in range(3):
                xy = (x, 76-31*i)
                if j == 1:
                    node(c, xy, "x"+str(i+1) if 6 not in rows[:i]+rows[i+1:] else "0",
                         SEA, 11, art.MIST)
                else:
                    node(c, xy, "", QUIET, 4, art.MIST)
    c.save()


def weights(work):
    table = grid105.weights()
    points, grids = grid105.check_points(table), grid105.check_grids(table)
    if (len(points), len(grids), points[0], grids[0]) != (76, 140, 50883, 304):
        raise ValueError("slack counts")
    # Check the illustrated point graph on the first and eighth pages.
    if table[2, 2][6] != 3 or table[2, 4][4] != 0:
        raise ValueError("point example")
    lines = []
    for (i, j), row in sorted(table.items()):
        entries = [rf"\key{{{i}, {j}}}"] + [f"${v}$" for v in row]
        lines.append(" & ".join(entries) + r" \\")
    lines.append(r"\bottomrule")
    (work / "weights.tex").write_text("\n".join(lines) + "\n", encoding="ascii")


if __name__ == "__main__":
    art.build_supplement(HERE, "conway-grid105-zh.pdf",
                         (example, repetition, matching, columns, weights), pages=10)
