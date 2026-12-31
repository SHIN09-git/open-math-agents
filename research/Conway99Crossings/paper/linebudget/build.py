"""Build the Chinese grid-96 note from the checked integer transcripts."""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import combinations
from math import cos, sin, pi
from pathlib import Path
import os

from reportlab import __file__ as reportlab_file
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas

HERE = Path(__file__).resolve().parent
DATA = HERE.parents[1] / "density" / "linebudget"
spec = spec_from_file_location("note_art", HERE.parent / "four" / "build.py")
art = module_from_spec(spec)
spec.loader.exec_module(art)
INK, SEA, RUST, QUIET, RULE, MIST = art.INK, art.SEA, art.RUST, art.QUIET, art.RULE, art.MIST
edge, label, node = art.edge, art.label, art.node


def sheet(work, name, h, splits=()):
    font = Path(reportlab_file).parent / "fonts" / "VeraBd.ttf"
    pdfmetrics.registerFont(TTFont("VeraBold", str(font)))
    c = canvas.Canvas(str(work / (name + ".pdf")), pagesize=(480, h),
                      invariant=True, initialFontName="VeraBold")
    c.setTitle(name)
    for x in splits:
        edge(c, (x, 6), (x, h-6), RULE, .6)
    return c


def show_graph(c, pos, code, accents=(), radius=10):
    for i,j in zip(code[::2],code[1::2]):
        edge(c,pos[int(i)],pos[int(j)],INK,1.45)
    for i, xy in enumerate(pos):
        node(c,xy,i,RUST if i in accents else SEA,radius,None if i in accents else MIST)


def front(work):
    c = sheet(work, "grid", 164, [240])
    grid = [[(51+68*j,130-48*i) for j in range(3)] for i in range(3)]
    for seq in (grid, list(zip(*grid))):
        for j, (u, _, v) in enumerate(seq):
            edge(c,u,v,INK if j == 0 else SEA,1.5)
            if u[1] == v[1]:
                y = u[1]+(25 if j == 0 else -25)
                c.bezier(*u,83,y,155,y,*v)
            else:
                x = u[0]+(-27 if j == 0 else 27)
                c.bezier(*u,x,109,x,55,*v)
    for i,row in enumerate(grid):
        for j,xy in enumerate(row):
            if i == j == 0:
                node(c,xy,"p",RUST,11)
            elif not i or not j:
                node(c,xy,("a" if not i else "b")+str(i+j-1),INK,11)
            else:
                node(c,xy,f"{j-1}{i-1}",SEA,11,MIST)

    # The second of the ten graphs. Vertices 0,1,2 span a triangle.
    code = read("nine-counts.txt")[1][0]
    pos = [(351,144),(278,48),(424,48),(269,119),(435,119),(351,16),(351,79)]
    show_graph(c,pos,code,[6])
    c.save()


def bridges(work):
    c = sheet(work,"bridges",143,[240])
    # Two disjoint squares. The four matching edges preserve the top and bottom.
    a = [(17,110),(223,110),(223,19),(17,19)]
    b = [(70,83),(170,83),(170,46),(70,46)]
    for square in (a,b):
        for k in range(4):
            edge(c,square[k],square[(k+1)%4],SEA if k%2 == 0 else QUIET,
                 2.6 if k%2 == 0 else 1.2)
    for i,(x,y) in enumerate(zip(a,b)):
        edge(c,x,y,RUST,1.5)
        node(c,x,"a"+str(i),INK,10)
        node(c,y,"b"+str(i),SEA,10,MIST)
    label(c,(120,129),"X",INK)
    label(c,(120,64),"Y",SEA)

    t = [(314,109),(314,32),(260,71)]
    u = [(406,109),(406,32),(460,71)]
    for tri in (t,u):
        art.cycle(c,tri)
    for j in (0,1):
        edge(c,t[j],u[j],RUST,1.8)
    for pts, names in [(t,("p","a","q")),(u,("y","b","r"))]:
        for j,xy in enumerate(pts):
            node(c,xy,names[j],QUIET if j == 2 else SEA,10,None if j == 2 else MIST)
    label(c,(282,114),"T",SEA)
    label(c,(438,114),"U",SEA)
    c.save()


def mates(work):
    c = sheet(work,"mates",120,[160,320])
    for k in range(3):
        mid = 80+160*k
        pts = [(mid-36,78),(mid+36,78),(mid-36,19),(mid+36,19)]
        a,b = (i for i in (1,2,3) if i != k+1)
        edge(c,pts[a],pts[b],SEA,1.7)
        if k == 2:
            edge(c,pts[0],pts[3],art.HexColor("#ffffff"),6)
        edge(c,pts[0],pts[k+1],RUST,2.2)
        for j,pos in enumerate(pts):
            choice = j in (0,k+1)
            node(c,pos,j,RUST if choice else SEA,10,None if choice else MIST)
        label(c,(mid,107),"ABC"[k],INK,12)
    c.save()


def exclusions(work):
    c = sheet(work,"excluded",145,[240])
    pts = [(120+82*sin(2*pi*i/7),71+57*cos(2*pi*i/7)) for i in range(7)]
    c.setDash(4,3)
    edge(c,pts[0],pts[3],RUST,2)
    c.setDash()
    show_graph(c,pts,"56341206452301")
    pos = [(360,128),(266,81),(316,81),(316,21),(454,81),(404,81),(404,21)]
    show_graph(c,pos,"4536120502562325",[2,5])
    c.save()


def corners(work):
    c = sheet(work,"corners",106,[160,320])
    for k,edges in enumerate([[(0,1),(0,2)],[(0,1),(2,3)],[(0,3),(1,2)]]):
        mid = 80+160*k
        pts = [(mid-37,84),(mid+37,84),(mid-37,21),(mid+37,21)]
        for a,b in ((0,1),(0,2),(2,3),(1,3)):
            edge(c,pts[a],pts[b],RULE,.7)
        for a,b in edges:
            if (a,b)==(1,2):
                edge(c,pts[a],pts[b],art.HexColor("#ffffff"),6)
            edge(c,pts[a],pts[b],RUST if k==2 else SEA,2.2)
        for j,xy in enumerate(pts):
            val=2-sum(j in pair for pair in edges)
            node(c,xy,val,RUST if val==0 else INK,11,None if val==0 else MIST)
    c.save()


def read(name):
    return [r.split() for r in (DATA/name).read_text(encoding="ascii").splitlines()]


def tab(work, name, rows):
    (work/name).write_text("".join(" & ".join(map(str,row))+r" \\"+"\n" for row in rows),
                           encoding="ascii")


def data(work):
    rates = read("rates.txt")
    if rates[0] != ["6000","-59700"]:
        raise ValueError("scale")
    tab(work,"rates.tex",rates[1:])
    fees={(int(d),int(s)):int(v) for d,s,v in read("fees.txt")}
    if len(fees)!=783 or fees[4,40020]!=3467 or 3*fees[4,40020]-6*int(rates[5][1])!=3:
        raise ValueError("fibre example")
    fibres = read("fibre-counts.txt")
    tab(work,"fibres.tex",[[row[j] for j in (0,2,3,4,5,6)] for row in fibres])
    graph_rows=read("nine-counts.txt")
    high=read("high.txt")
    totals=Counter(row[0] for row in high)
    if (sum(int(r[1]) for r in graph_rows),len(high))!=(122359,142):
        raise ValueError("matrix census")
    if any(totals[r[0]]!=int(r[2]) for r in graph_rows):
        raise ValueError("high case counts")
    if any(len(r)!=81 or int(r[1])<=-59700 or len(r[2])!=24 for r in high):
        raise ValueError("high case format")
    tab(work,"nine.tex",[[r"\texttt{"+r[0]+"}",*r[1:]] for r in graph_rows])
    first = high[:4]
    if len({tuple(r[3:]) for r in first})!=1 or len({r[2]for r in first})!=4:
        raise ValueError("loop example")
    code = first[0][0]
    edges = {code[i:i+2] for i in range(0,len(code),2)}
    missing = [f"{i}{j}" for i,j in combinations(range(7),2) if f"{i}{j}" not in edges]
    if (code != "010203041213142535" or missing[6:9:2] != ["26","36"]
            or first[3][2] != "00"*6+"200020"+"00"*3):
        raise ValueError("fourth row")
    (work/"missing.tex").write_text(r"\texttt{"+r"\quad ".join(missing)+"}%",encoding="ascii")
    tab(work,"loops.tex",[[r"\texttt{"+r[2]+"}",r[1]]for r in first])
    moments = read("moment-counts.txt")
    if [sum(int(r[i]) for r in moments) for i in range(1,5)] != [142,7,24858,0]:
        raise ValueError("second moments")
    tab(work,"moment.tex",[[r"\texttt{"+r[0]+"}",*r[1:]]for r in moments])
    square = read("square-counts.txt")
    if [r[0] for r in square]!=[s for s, in read("cases.txt")] or any(int(r[-1]) for r in square):
        raise ValueError("square coverage")
    if Counter(len(r[0]) for r in square)!={14:7,16:19}:
        raise ValueError("square cases")
    low=read("points.txt")
    if any(sum(map(int,r[3:7]))!=int(r[2]) for r in low[:3]):
        raise ValueError("orbit count")
    tab(work,"low.tex",low[:3])
    caps={9:-59700,**{int(r[0]):int(r[7]) for r in low[:3]}}
    if any(2*c>-119400+655335*(9-e) for e,c in caps.items()):
        raise ValueError("score")
    if max(map(int,low[-1][1:]))!=-12285:
        raise ValueError("total")
    tab(work,"caps.tex",[[e,9-e,caps[e],-119400+655335*(9-e)-2*caps[e]] for e in (9,8,7,5)])


if __name__ == "__main__":
    os.environ.setdefault("SOURCE_DATE_EPOCH","1798761600")
    art.build_supplement(HERE,"conway-grid96-zh.pdf",
                         (data,front,bridges,mates,exclusions,corners),pages=9)
