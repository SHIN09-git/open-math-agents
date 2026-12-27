"""Draw the paper's vector figures. Run in this directory with ReportLab installed."""
from math import cos, sin, pi
from pathlib import Path
import sys

from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

BASE = Path(__file__).resolve().parent
sys.path.insert(0, str(BASE.parent))
from resolution import support  # noqa: E402

INK, BLUE, RUST = "#192E42", "#006B68", "#AC461D"
MUTED, RULE, PAPER = "#4F6273", "#B2C5CA", "#FFFFFF"
W = 456


def begin(name, height):
    global cv
    cv = Canvas(name + ".pdf", pagesize=(W, height), invariant=1)
    cv.setTitle(name.capitalize())
    cv.setLineCap(1)
    cv.setLineJoin(1)


def segment(p, q, color=INK, width=1, dash=False):
    cv.setStrokeColor(HexColor(color))
    cv.setLineWidth(width)
    cv.setDash([3.6, 2.3] if dash else [])
    cv.line(*p, *q)
    cv.setDash([])


def dot(p, r=3.7, fill=PAPER, stroke=INK, width=1.2):
    cv.setFillColor(HexColor(fill))
    cv.setStrokeColor(HexColor(stroke))
    cv.setLineWidth(width)
    cv.circle(*p, r, stroke=1, fill=1)


def label(x, y, s, size=9.4, color=INK, font="Helvetica"):
    cv.setFillColor(HexColor(color))
    cv.setFont(font, size)
    cv.drawCentredString(x, y, s)


def arrays():
    begin("arrays", 97)
    edges = [(0, 1), (2, 3), (0, 2), (1, 3)]
    variants = [("Grid", "(0, 0)", [0, 1, 2, 3]),
                ("Oriented", "(2, 0)", [0, 1]),
                ("Mixed", "(1, 1)", [0, 2]),
                ("One side", "(2, 1)", [0])]
    for i, (title, defects, ids) in enumerate(variants):
        u = 57 + 114 * i
        if i:
            segment((u - 57, 5), (u - 57, 92), RULE, 0.5)
        label(u, 83, title, 10, INK, "Helvetica-Bold")
        points = [(u + a, b) for b in (65, 32) for a in (-19, 19)]
        hit = set()
        for j in ids:
            a, b = edges[j]
            segment(points[a], points[b], BLUE, 2.2)
            hit.update((a, b))
        for j, p in enumerate(points):
            dot(p, 3.9, BLUE if j in hit else PAPER, BLUE if j in hit else RUST, 1.7)
        label(u, 8, defects, 10, INK)
    cv.save()


def crossing():
    begin("crossing", 128)
    for mirror in (False, True):
        def pt(i, j):
            x = 23 + 53 * i
            return (W - x if mirror else x, 104 - 39 * j)
        for i in range(3):
            segment(pt(i, 0), pt(i, 2), RULE, 1.15)
            segment(pt(0, i), pt(2, i), RULE, 1.15)
        for j in (1, 2):
            segment(pt(0, j), pt(2, j), BLUE, 2.6)
        for i in range(3):
            for j in range(3):
                x, y = pt(i, j)
                if i and j:
                    letter = "abcd"[(j - 1) * 2 + i - 1] + ("'" if mirror else "")
                    dot((x, y), 8, BLUE, BLUE)
                    label(x, y - 3.4, letter, 11, PAPER, "Times-Italic")
                elif j:
                    dot((x, y), 5.7, PAPER, RUST, 1.9)
                    dot((x, y), 1.5, RUST, RUST, 0.5)
                elif i:
                    dot((x, y), 3.4, PAPER, MUTED)
                else:
                    dot((x, y), 7.8, INK, INK)
                    label(x, y - 2.9, "p", 11, PAPER, "Times-Italic")
        label(pt(1, 0)[0], 117, "H" if mirror else "G", 12, INK, "Times-BoldItalic")
    label(228, 98, "Matched edges", 10.2, INK, "Helvetica-Bold")
    for i, (s, t) in enumerate((("ab", "a'b'"), ("cd", "c'd'"))):
        y = 65 - i * 39
        segment((144, y), (177, y), RULE, 1, True)
        segment((279, y), (312, y), RULE, 1, True)
        label(198, y - 3.6, s, 12.5, BLUE, "Times-Italic")
        label(258, y - 3.6, t, 12.5, BLUE, "Times-Italic")
        segment((216, y), (240, y), INK, 0.9)
        for a in (-1, 1):
            for b in (-1, 1):
                segment((228 + a * 12, y), (228 + a * 8, y + b * 2.4), INK, 0.9)
    for x in (23, 433):
        label(x, 4, "tips", 9, RUST)
    cv.save()


def cycles():
    begin("corners", 123)
    for k in range(4):
        u = 57 + 114 * k
        if k:
            segment((u - 57, 5), (u - 57, 118), RULE, 0.5)
        label(u, 108, "k = %d" % k, 10, INK, "Helvetica-Bold")
        adj = support(k)
        left, loops = set(range(12)), []
        while left:
            first = min(left)
            v, path = first, []
            while v in left:
                path.append(v)
                left.remove(v)
                candidates = sorted(adj[v] & left)
                v = candidates[0] if candidates else first
            assert first in adj[path[-1]]
            loops.append(path)
        loops.sort(key=len)
        label(u, 5, " + ".join("C%d" % len(seq) for seq in loops), 9.4, INK)
        for i, seq in enumerate(loops):
            n = len(seq)
            if len(loops) == 1:
                cx, cy, r = u, 60, 36
            elif len(loops[0]) == 3:
                cx, cy, r = [(u - 33, 76, 12), (u + 15, 53, 30)][i]
            else:
                cx, cy, r = [(u - 26, 76, 18), (u + 21, 47, 24)][i]
            pts = [(cx + r * sin(2*pi*j/n), cy + r * cos(2*pi*j/n)) for j in range(n)]
            for j, t in enumerate(seq):
                same = t // 4 == seq[j-1] // 4
                segment(pts[j-1], pts[j], BLUE if same else RUST, 1.65, not same)
            for p in pts:
                dot(p, 2.8, PAPER, INK, 1.1)
    cv.save()


def binary():
    begin("binary", 111)
    loc = [(21, 78), (86, 78), (86, 19), (21, 19)]
    for n, p in enumerate(loc):
        c = BLUE if n % 2 == 0 else RUST
        q = loc[(n + 1) % 4]
        segment(p, q, c, 2.1, n % 2)
        x, y = (p[0]+q[0])/2, (p[1]+q[1])/2
        dot((x, y), 7.2, PAPER, PAPER)
        label(x, y-3.7, "-" if n % 2 else "+", 15, c, "Helvetica-Bold")
    for i, (x, y) in enumerate(loc):
        dot((x, y), 7.5, INK, INK)
        label(x, y - 3.6, "abcd"[i], 11, PAPER, "Times-Italic")
    label(53.5, 98, "Patch signs", 9.8, INK, "Helvetica-Bold")
    segment((111, 6), (111, 104), RULE, 0.5)
    label(220, 98, "Four binary choices", 9.8, INK, "Helvetica-Bold")
    for i, b in enumerate([0, 1, 1, 0]):
        x = 146 + i * 42 + (18 if i > 1 else 0)
        segment((x, 25), (x, 71), RUST, 1.8)
        for j in (0, 1):
            y = 71 - j * 46
            dot((x, y), 6.9, BLUE if j == b else PAPER, BLUE if j == b else RUST, 1.2)
            label(x, y - 3.05, str(j), 9, PAPER if j == b else RUST, "Helvetica-Bold")
    for x, t in ((167, "bc"), (269, "da")):
        label(x, 2.6, t, 11, INK, "Times-Italic")
    segment((324, 6), (324, 104), RULE, 0.5)
    label(391, 98, "An example", 9.8, INK, "Helvetica-Bold")
    label(391, 49, "0 1 1 0", 18, BLUE, "Courier-Bold")
    label(391, 24, "one choice per edge", 9, MUTED)
    cv.save()


if __name__ == "__main__":
    arrays()
    crossing()
    cycles()
    binary()
