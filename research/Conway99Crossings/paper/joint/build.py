"""Build the illustrated note on the lower bound of 1,338.

The tables and worked example are read from the integer verification.
"""
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import os
import sys

from reportlab.lib.colors import HexColor

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DATA = ROOT / "joint"
sys.path.insert(0,str(DATA))
from edges import counts, decode, PAIRS, ensure

spec = spec_from_file_location("drawing", HERE.parent / "linebudget" / "build.py")
drawing = module_from_spec(spec)
spec.loader.exec_module(drawing)
sheet, tab, art = drawing.sheet, drawing.tab, drawing.art
edge, node, label = art.edge, art.node, art.label
INK, SEA, RUST, QUIET, RULE, MIST = art.INK, art.SEA, art.RUST, art.QUIET, art.RULE, art.MIST
PEACH = HexColor("#FCECE2")


def read(name):
    return [s.split() for s in (DATA/name).read_text(encoding="ascii").splitlines()]


def name(e):
    return "%d%d" % e


def selected():
    record = read("last.txt")[21]
    n,w,*raw = record
    ensure(n == "98" and w == read("pending.txt")[97][0], "worked table")
    f = [p for i,p in enumerate(PAIRS) if w[2*i] != '-']
    ensure(len(f) == 12, "dimension")
    gram = [[0]*12 for _ in f]
    values = iter(map(int,raw))
    for a,b in combinations_with_replacement(range(12),2):
        gram[a][b] = gram[b][a] = next(values)
    profiles = {}
    for i in range(7):
        for h in f:
            if i in h:
                profiles[i,h] = [tuple((name(f[next(values)]),name(f[next(values)]))
                                       for _ in range(4)) for _ in range(next(values))]
    ensure(not list(values), "unused signature")
    return w, f, gram, profiles


def first(work):
    c = sheet(work,"pair",150,[233])
    for T in [[(34,75),(92,123),(92,27)],[(196,75),(138,123),(138,27)]]:
        for a,b in combinations(T,2):
            edge(c,a,b,SEA,1.8)
    for y in (27,123):
        edge(c,(92,y),(138,y),RUST,2.8)
    for x,y,t in ((34,75,"p"),(92,123,"a"),(92,27,"b"),(138,123,"c"),(138,27,"d"),(196,75,"q")):
        tip = x in (34,196)
        node(c,(x,y),t,RUST if tip else SEA,11,None if tip else MIST)
    w,f,_,_ = selected()
    pos = [(353,32),(260,75),(446,75),(309,124),(397,124),(309,49),(397,49)]
    for i,j in PAIRS:
        if (i,j) not in f:
            edge(c,pos[i],pos[j],INK,1.5)
    for i,v in enumerate(pos):
        node(c,v,i,RUST if not i else SEA,10,None if not i else MIST)
    c.save()


def fibres(work):
    c = sheet(work,"fibres",148)
    y = [115,89,50,24]
    cols = (64,222,403)
    for i in range(4):
        edge(c,(cols[0],y[i]),(cols[1],y[i]),RULE,1.5)
    for i,j in enumerate([2,3,1,0]):
        edge(c,(cols[1],y[i]),(cols[2],y[j]),RUST if i<2 else SEA,1.6)
    for x,t in zip(cols,("A","B","C")):
        label(c,(x,138),t,INK,12)
        edge(c,(x,115),(x,89),RUST,2.5)
        edge(c,(x,50),(x,24),SEA,2.5)
        for i in range(4):
            node(c,(x,y[i]),i,RUST if i<2 else SEA,9,PEACH if i<2 else MIST)
    for h,z in ((102,"0"),(37,"2")):
        label(c,(28,h),z,QUIET,10)
        label(c,(444,h),"X05" if h==102 else "X25",QUIET,10)
    c.save()


def bridge(work):
    c = sheet(work,"cycle",127,[235])
    # A split pair, with one neighbour from each of j and k.
    for y in (95,32):
        edge(c,(56,y),(185,y),SEA,1.7)
    edge(c,(185,95),(185,32),RUST,2)
    edge(c,(56,95),(56,32),RULE,.8)
    for x,y,t in ((56,95,"j"),(56,32,"k"),(185,95,"a"),(185,32,"b")):
        node(c,(x,y),t,SEA if x==56 else RUST,10,MIST if x==56 else PEACH)
    label(c,(206,64),"U",RUST,11)
    label(c,(32,64),"D",QUIET,10)
    left, right = [(295,95),(295,32)],[(421,95),(421,32)]
    for a in left:
        for b in right:
            edge(c,a,b,RUST if b == right[0] else SEA,1.7)
    for u,t in zip(left+right,["j","k","U","V"]):
        node(c,u,t,RUST if t=="U" else SEA,11,PEACH if t=="U" else MIST)
    c.save()


def matrix(work):
    w,f,g,_ = selected()
    c = sheet(work,"gram",228)
    x0,y0 = 56,197
    for i,e in enumerate(f):
        col = RUST if e in ((0,4),(1,2)) else QUIET
        label(c,(x0+33*i,215),name(e),col,10)
        label(c,(23,y0-16.4*i),name(e),col,10)
    for i,row in enumerate(g):
        for j,v in enumerate(row):
            x,y = x0+33*j,y0-16.4*i
            c.setFillColor(PEACH if v<0 else MIST if v>0 else HexColor("#F5F7F8"))
            c.rect(x-15.7,y-7.5,31.4,15,stroke=0,fill=1)
            label(c,(x,y),v,RUST if v<0 else SEA if v else QUIET,9)
    c.save()


def witness(work):
    w, f, g, profiles = selected()
    (index,raw), = read("example.txt")
    ensure(index=="22" and counts(w,raw,25,14)==(0,22)
           and counts(w,raw,14,25)==(116,0), "example")
    rows,_,_,_ = decode(w,raw)
    ensure(PAIRS[25//4]==(1,2) and PAIRS[14//4]==(0,4), "corner numbers")
    ensure(g[f.index((0,5))][f.index((2,5))] == -4, "across count")
    example = [(i,"".join(x+y for x,y in profiles[i,(1,2)][0])) for i in (1,2)]
    ensure(example == [(1,"0114011612161216"),(2,"0212021202252325")], "profiles")
    c = sheet(work,"rows",85)
    for j,e in enumerate(f):
        label(c,(57+35*j,70),name(e),QUIET,10)
    for i,y in ((25,44),(14,17)):
        label(c,(20,y),i,INK,11)
        for j,v in enumerate(rows[i]):
            x=57+35*j
            c.setFillColor(PEACH if v<0 else MIST if v>0 else HexColor("#F5F7F8"))
            c.rect(x-16,y-10,32,20,stroke=0,fill=1)
            label(c,(x,y),v,RUST if v<0 else SEA if v else QUIET,10)
    c.save()


def balance(work):
    """Render all ten groups disjoint from 13 and the entries at column 05."""
    word, f, _, _ = selected()
    (_,raw), = read("example.txt")
    rows,_,_,_ = decode(word,raw)
    groups = {e: rows[4*i:4*i+4] for i,e in enumerate(PAIRS)}
    grid, column = (1,3), (0,5)
    ensure(grid not in f and not any(any(r) for r in groups[grid]), "grid 13")
    disjoint = [e for e in PAIRS if set(grid).isdisjoint(e)]
    values = {e:[r[f.index(column)] for r in groups[e]] for e in disjoint}
    ensure(len(values)==10 and values[(4,6)]==[1,0,-1,0], "exception in column 05")
    for e,v in values.items():
        if e != (4,6):
            ensure(v == [int(e==(0,5))-int(e==(2,5))]*4, "constant group")
    c = sheet(work,"balance",137)
    for j,e in enumerate(disjoint):
        x = 44+45*j
        special = e==(4,6)
        label(c,(x,120),name(e),RUST if special else INK,11)
        for i,v in enumerate(values[e]):
            y = 95-24*i
            c.setFillColor(PEACH if v<0 else MIST if v>0 else HexColor("#F4F6F8"))
            c.rect(x-20,y-11,40,22,stroke=0,fill=1)
            label(c,(x,y),v,RUST if v<0 else SEA if v>0 else QUIET,11)
        if special:
            c.setLineWidth(1.5)
            c.setStrokeColor(RUST)
            c.rect(x-21,11,42,96,stroke=1,fill=0)
    c.save()


def data(work):
    pending = read("pending.txt")
    matrices = read("matrix-counts.txt")
    last = read("last.txt")
    corner = read("corner-counts.txt")
    ensure(len(pending)==185 and len(matrices)==186 and len(last)==len(corner)==74,"counts")
    result = []
    for e in (7,8,9):
        ids = [i for i,r in enumerate(pending,1) if r[0].count("--")==e]
        totals = [sum(int(matrices[i-1][j]) for i in ids) for j in (2,3)]
        selected_rows = [r for r in corner if int(r[0]) in ids]
        results = [sum(int(r[j]) for r in selected_rows) for j in (2,3,4)]
        result.append([e,len(ids),*totals,len(selected_rows),*results])
    sums = [sum(row[j] for row in result) for j in range(1,8)]
    ensure(sums == [185,31751,19281,74,115028,513,0], "census")
    ensure([i for i,r in enumerate(corner,1) if int(r[3])] == [22], "last case")
    ensure([r[0] for r in last] == [r[0] for r in corner], "order")
    tab(work,"census.tex",result)
    tab(work,"end.tex",[[i,r[0],*r[2:]] for i,r in enumerate(corner,1) if int(r[2])])
    ensure(38*(30*99-2*1335)-3*(316*12-9)==51,"sum")


if __name__ == "__main__":
    os.environ.setdefault("SOURCE_DATE_EPOCH","1798761600")
    art.build_supplement(HERE,"conway-joint1338-zh.pdf",
                         (data,first,fibres,bridge,matrix,witness,balance),pages=12)
