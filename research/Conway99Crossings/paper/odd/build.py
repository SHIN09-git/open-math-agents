"""Chinese supplement on the two-edge pairs. Diagrams and tables use the proof data."""

from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT))
import oriented

spec = spec_from_file_location("conway_pdf", HERE.parent / "four" / "build.py")
art = module_from_spec(spec)
spec.loader.exec_module(art)

INK, SEA, RUST, QUIET = art.INK, art.SEA, art.RUST, art.QUIET
edge, node, label = art.edge, art.node, art.label


def faces(work):
    c = art.figure(work, "faces", 136)
    for side in range(2):
        # Two horizontal matching edges, drawn as a pair of upright triangles.
        a = [(side*240+84, 105), (side*240+84, 31), (side*240+21, 68)]
        b = [(x+72 if i < 2 else x+198, y) for i, (x,y) in enumerate(a)]
        art.cycle(c, a, INK)
        art.cycle(c, b, INK)
        for i in (0, 1):
            edge(c, a[i], b[i], SEA, 2.4)
        if side:
            c.setLineWidth(1.9)
            c.setStrokeColor(RUST)
            c.bezier(*a[2], 249, 150, 471, 150, *b[2])
        for tri, tip in ((a, "q"), (b, "r")):
            for i, v in enumerate(tri):
                node(c, v, tip if i == 2 else "", RUST if i == 2 else INK,
                     10 if i == 2 else 4, art.MIST if i == 2 else None)
        label(c, (side*240+120, 65), 2+side, SEA if side == 0 else RUST, 17)
    c.save()


def corners(work):
    c = art.figure(work, "corners", 124)
    for side in (0, 1):
        x = 240*side
        pts = [(x+91, 92), (x+166, 92), (x+91, 22), (x+166, 22)]
        for u,v in ((0,1),(0,2),(1,3),(2,3)):
            edge(c, pts[u], pts[v], art.RULE)
        for u,v in (((0,1), (2,3)) if side == 0 else ((0,1),(0,2))):
            edge(c, pts[u], pts[v], SEA, 2.5)
        for j, (a,b) in enumerate(pts):
            z = (0,1,1,2)[j] if side else 1
            node(c, (a,b), z, RUST if z==2 else SEA, 11, art.MIST)
        for j in range(2):
            label(c, (x+48,92-70*j), "a"+str(j), QUIET)
            label(c, (x+91+75*j, 115), "b"+str(j), QUIET)
    c.save()


def red(work):
    c = art.figure(work, "red", 144)
    for panel in (0, 1):
        start = 240*panel+66
        rows = (("T","U+","U-"), ("U+","B","C"))[panel]
        for j in range(3):
            edge(c, (start+63*j, 18), (start+63*j, 122), art.RULE)
        for k, line in enumerate(rows):
            col = RUST if line=="T" else (SEA if line.startswith("U") else INK)
            y = 122-52*k
            label(c, (start-40,y), line, col)
            edge(c, (start,y), (start+126,y), col, 1.9)
            for j in range(3):
                node(c, (start+63*j,y), "", col, 5, art.MIST)
    c.save()


def squares(work):
    c = art.figure(work, "squares", 143)
    points = {"A":(120,109), "B":(120,31), "C":(24,109), "D":(24,31),
              "E":(216,109), "F":(216,31)}
    for h, d, col in (("AB","i",RUST), ("CD","i",RUST), ("EF","i",RUST),
                      ("AC","j",SEA), ("BD","j",SEA), ("AE","k",INK), ("BF","k",INK)):
        a,b = (points[v] for v in h)
        edge(c,a,b,col,1.8)
        label(c, ((a[0]+b[0])/2+10*(d=="i"), (a[1]+b[1])/2+10*(d!="i")), d, col)
    for t, p in points.items():
        node(c,p,t,RUST if t in "AB" else INK,10)
    # V has 24 vertices; only 6 targets are available, each with three neighbours.
    for n in range(24):
        pt = (268+20*(n%4), 119-19*(n//4))
        node(c, pt, "", SEA, 4, art.MIST)
    for n in range(6):
        x,y = (422,119-19*n)
        for j in range(3):
            edge(c, (x+5,y), (x+26,y+6-6*j), RUST, 1.1)
        node(c,(x,y),"",RUST,5)
    label(c,(297,8),"V",SEA)
    label(c,(422,8),"Y",RUST)
    label(c,(371,73),"24 > 18",INK,12)
    c.save()


def marks(work):
    c = art.figure(work, "marks", 105)
    for panel, signs in enumerate(((1,1,-2), (1,-2,-2))):
        x=240*panel
        edge(c,(x+32,57),(x+207,57),art.RULE,1.6)
        for j,v in enumerate(signs):
            pt = x+32+87*j,57
            col = SEA if v==1 else RUST
            node(c,pt,"+1" if v==1 else "-2",col,15,art.MIST)
            label(c,(pt[0],88),"0" if v==1 else "> 0",col)
        label(c,(x+119,14),f"= {sum(signs)}",INK,13)
    c.save()


def split(work):
    c = art.figure(work, "split", 118)
    for j in range(3):
        pts = [(29+90*j,88), (29+90*j,24)]
        for p in pts:
            node(c,p,"",INK,5)
        edge(c,(pts[0][0],82),(pts[0][0],30),art.RULE)
    edge(c,(34,24),(114,88),SEA,2)
    edge(c,(124,24),(204,24),SEA,2)
    c.setStrokeColor(RUST)
    c.setLineWidth(1.8)
    c.bezier(29,93,47,121,194,121,209,93)
    for j, t in enumerate("jkl"):
        label(c, (29+90*j,8),t,INK,10)
    tri=[(362,97),(286,23),(438,23)]
    art.cycle(c,tri,SEA)
    for j,p in enumerate(tri):
        node(c,p,("j","k","l")[j],INK,11,art.MIST)
    c.save()

def exchange(work):
    c = art.figure(work, "exchange", 83)
    for col, ink in enumerate((RUST, SEA)):
        start = 73 + 240 * col
        for j, name in enumerate(("B", "C")):
            label(c, (start - 42, 68 - 53 * j), name, QUIET)
        for j in range(2):
            edge(c, (start + 98 * j, 68), (start + 98 * (j if col else 1 - j), 15),
                 ink, 2)
        for j in range(2):
            for k in range(2):
                node(c, (start + 98 * j, 68 - 53 * k), j + 2, ink, 10, art.MIST)
    c.save()


def four_pairs(work):
    c = art.figure(work, "four-pairs", 84)
    for panel in (0, 1):
        x = 61 + panel * 240
        pts = [(x, 69), (x + 118, 69), (x + 118, 15), (x, 15)]
        if not panel:
            art.cycle(c, pts, SEA)
        else:
            c.setStrokeColor(SEA)
            c.setLineWidth(1.5)
            for h in (x, x + 118):
                for dx in (-22, 22):
                    c.bezier(h, 69, h + dx, 59, h + dx, 25, h, 15)
        for j, (pt, text) in enumerate(zip(pts, ("j", "s", "k", "r"))):
            node(c, pt, text, RUST if j % 2 == 0 else INK, 10, art.MIST)
    c.save()


def tables(work):
    summary, data = [], []
    for name, (key, triples) in zip(("A1","A2","B1"), oriented.CERTIFICATES.items(), strict=True):
        count, minima = oriented.inequality(key, triples)
        data.append((count, sum(minima)))
        summary.append(rf"\key{{{name}}} & {len(triples)} & {count} & {sum(minima)}"
                       + rf" & {4*sum(minima)} \\")
        if name=="A2":
            row = ",".join(map(str,minima))
            (work/"minima.tex").write_text(r"\big("+row+r"\big)"+"\n",encoding="ascii")
    if data != [(82,5),(84,2),(150,1)]:
        raise ValueError(data)
    (work/"bounds.tex").write_text(r"\newcommand{\boundsrows}{" + "\n".join(summary) + "}\n",
                                   encoding="ascii")

    def read(name):
        path = ROOT/"mates"/("bound_"+name+".txt")
        return [tuple(map(int,row.split())) for row in path.read_text("ascii").splitlines()]

    alpha, beta, b, eta, tau, _ = read("coefficients")[0]
    rate, = read("mark")[0]
    cells = {k[:4]:k[4] for k in read("cells")}
    if (alpha, beta, b, eta, tau, rate) != (1000000,-7848000,25170,116072,63988,13468):
        raise ValueError("unexpected coefficients")
    if 2*(eta+6*tau) != alpha or 99*beta+777*alpha != 48000:
        raise ValueError("integer threshold")
    edges = [(i,j) for i,j in combinations(range(2,7),2) if (i,j) not in {(2,4),(3,5)}]
    deg = [sum(i in edge for edge in edges) for i in range(7)]
    m = sum(set(a).isdisjoint(c) for a,c in combinations(edges,2))
    keys = [(deg[i],deg[j],9-deg[i]-deg[j],0) for i,j in edges]
    w = sum(cells[k] for k in keys)
    if deg != [0,0,3,3,3,3,4] or m != 10 or w != 4*(151989+101319):
        raise ValueError("point example")
    gap = 4*b*m + w - 20*101010 + 2*tau + 2*rate - (8*alpha+beta)
    if gap != 2744:
        raise ValueError("point gap")


if __name__ == "__main__":
    art.build_supplement(HERE, "conway-odd-zh.pdf",
                         (faces, corners, red, squares, marks, split,
                          exchange, four_pairs, tables), pages=20)
