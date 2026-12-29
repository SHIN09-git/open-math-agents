"""Build the illustrated Chinese proof of the 1,326 lower bound."""
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT))
import triads

spec = spec_from_file_location("previous_note", HERE.parent / "odd" / "build.py")
old = module_from_spec(spec)
spec.loader.exec_module(old)
art = old.art
INK, SEA, RUST, QUIET = art.INK, art.SEA, art.RUST, art.QUIET
edge, node, label = art.edge, art.node, art.label


def cycles(work):
    c = art.figure(work, "cycles", 119)
    for panel in range(2):
        x = panel*240
        left = [(54+x, 90), (54+x, 27)]
        right = [(184+x, 90), (184+x, 27)]
        for i, u in enumerate(left):
            for j, v in enumerate(right):
                col = QUIET if i == j else RUST if j and panel else SEA
                edge(c, u, v, col, 1 if i == j else 2.4)
        for k, side in enumerate((left, right)):
            node(c, side[0], "L", INK, 11)
            special = k and panel
            node(c, side[1], "*" if special else "H", RUST if special else SEA, 11, art.MIST)
            label(c, (side[0][0]+31*(2*k-1), 59), 4 if special else 7, QUIET, 13)
        label(c, (119+x, 106), "7 + 4" if panel else "7 + 7", INK, 12)
    c.save()


def triple(work):
    c = art.figure(work, "triple", 139)
    for panel in (0, 1):
        x = 240*panel
        pts = [(x+120,115), (x+47,25), (x+193,25)]
        if not panel:
            art.cycle(c, pts, SEA)
            for p, name in zip(pts, ("T","U","V")):
                node(c,p,name,INK,11,art.MIST)
            label(c, (x+120,56), "F", SEA, 13)
            for k in (0,1):
                label(c, (x+60+120*k,79), "11", QUIET)
            label(c,(x+120,11),"11",QUIET)
        else:
            a,b,m = (x+66,35),(x+174,35),(x+120,35)
            r,s,v = (x+66,103),(x+174,103),(x+120,103)
            edge(c, a,b, INK,2)
            edge(c, r,s, SEA,2)
            for u,w in ((a,r),(b,s)):
                edge(c,u,w,RUST,2)
            for t,name in ((a,"TU"),(b,"TV"),(m,"UV")):
                node(c,t,name,SEA,12,art.MIST)
            for t,name in ((r,"u"),(s,"v"),(v,"p")):
                node(c,t,name,INK,11)
            label(c,(x+30,103),"T",INK)
            label(c,(x+30,35),"L",SEA)
            label(c,(x+120,69),"c = 0",RUST,12)
    c.save()


def cells(work):
    c = art.figure(work, "cells", 152)
    for panel in range(2):
        x = 240*panel
        row = [i<=panel for i in range(3)]
        col = [True,False,False]
        pts = [[(x+54+j*66,125-i*46) for j in range(3)] for i in range(3)]
        for i in range(3):
            for a,b,flag in [(pts[i][0],pts[i][2],row[i]),(pts[0][i],pts[2][i],col[i])]:
                edge(c,a,b,SEA if flag else art.RULE,2.6 if flag else 1)
        value = 0
        for i in range(3):
            for j in range(3):
                blocked = sum(row)>row[i] and sum(col)>col[j]
                z = -(1+int(row[i] or col[j])) if blocked else 4*int(row[i] and col[j])
                value += z
                color = SEA if z>0 else RUST if z<0 else QUIET
                node(c,pts[i][j],"%+d"%z if z else 0,color,12,art.MIST if z>0 else None)
        label(c,(x+120,9),"sum = "+str(value),INK,10)
    c.save()


def cuts(work):
    c = art.figure(work, "cuts", 138)
    for panel in (0, 1):
        x=240*panel
        pts = [(x+120,114),(x+48,22),(x+192,22)]
        names = ("0","1","2") if not panel else ("0","2","4")
        for j,z in enumerate(("4","4","2+2t") if not panel else ("2+2t","4","4")):
            a,b = pts[j],pts[(j+1)%3]
            edge(c,a,b,RUST if z!="4" else SEA,2)
            if j==1:
                label(c,(x+120,10),z,SEA,10)
            else:
                label(c, (x+57+126*(j==2),78),z,RUST if z!="4" else SEA,11)
        for p,v in zip(pts,names):
            node(c,p,v,INK,10,art.MIST)
        label(c,(x+120,50),"3 + t",QUIET,12)
    c.save()


def tables(work):
    lines = (ROOT/"triads"/"bound_shapes.txt").read_text("ascii").splitlines()
    if len(lines) != 838 or sum(x.endswith("-") for x in lines) != 345:
        raise ValueError("bound table")
    if len(triads.transported()) != 12:
        raise ValueError("relabelings")
    codes = []
    for name, (key, (words, score)) in zip("ABCDE",triads.TRIANGLES.items(),strict=True):
        codes.extend((r"\key{"+name+r"}\quad\texttt{"+key+r"}\hfill "
                      + ("排除" if score is None else rf"$P_p\ge {score}$")+r"\par",
                      r"{\small\ttfamily "+words+r"\par}\vspace{4pt}"))
    (work/"codes.tex").write_text("\n".join(codes)+"\n",encoding="utf8")
    rows = []
    for k, (key, terms) in enumerate(triads.PRODUCTS.items(),1):
        count, minima = triads.oriented.inequality(key, terms)
        if (count,sum(minima)) != ((83,2),(81,2),(80,1))[k-1]:
            raise ValueError("signed products")
        rows.append(rf"{k} & \texttt{{{key}}} & {count} & {sum(minima)} \\")
    (work/"products.tex").write_text(r"\newcommand{\products}{"+"\n".join(rows)+"}\n",
                                     encoding="ascii")
    slope = triads.cap.TRIADS.slope
    if slope != 316 or slope*(2079-1323)-99*triads.cap.TRIADS.offset != 9:
        raise ValueError("summation")


PREPARE = (old.faces, cycles, triple, cells, cuts, tables)
if __name__ == "__main__":
    art.build_supplement(HERE, "conway-triads-zh.pdf", PREPARE, pages=14)
