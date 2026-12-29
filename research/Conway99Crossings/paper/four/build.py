"""Build the Chinese four-line supplement with vector figures and checked tables."""

from itertools import combinations
from pathlib import Path
from struct import iter_unpack
import os
import shutil
import subprocess
import sys
import tempfile

from reportlab import __file__ as reportlab_file
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from pdfminer.cmapdb import CMapDB
from pypdf import PdfReader, PdfWriter
from pypdf.generic import DecodedStreamObject, NameObject

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
INK, SEA, RUST, QUIET, RULE, MIST = map(
    HexColor, ("#192E42", "#006B68", "#A43D18", "#4B5F72", "#BBCBCF", "#EAF5F2")
)


def figure(work, name, height):
    font = Path(reportlab_file).parent / "fonts" / "VeraBd.ttf"
    pdfmetrics.registerFont(TTFont("VeraBold", str(font)))
    c = canvas.Canvas(str(work / (name + ".pdf")), pagesize=(480, height),
                      invariant=True, initialFontName="VeraBold")
    c.setTitle(name)
    c.setStrokeColor(RULE)
    c.setLineWidth(0.6)
    c.line(240, 7, 240, height - 7)
    return c


def label(c, xy, value, col=INK, size=11, font="VeraBold"):
    x, y = xy
    c.setFillColor(col)
    c.setFont(font, size)
    c.drawCentredString(x, y - 0.34 * size, str(value))


def node(c, xy, value, col=INK, radius=9, fill=None):
    c.setLineWidth(1.2)
    c.setStrokeColor(col)
    c.setFillColor(fill or HexColor("#FFFFFF"))
    c.circle(*xy, radius, stroke=1, fill=1)
    label(c, xy, value, col, 10)


def edge(c, u, v, col=QUIET, width=1.3):
    c.setStrokeColor(col)
    c.setLineWidth(width)
    c.line(*u, *v)


def cycle(c, points, col=SEA):
    for a, b in zip(points, points[1:] + points[:1]):
        edge(c, a, b, col, 1.5)


def grids(work):
    c = figure(work, "grids", 143)
    grid = [[(47 + 72 * j, 116 - 48 * i) for j in range(3)] for i in range(3)]
    # Every row and column is a triangle. Arcs join its two nonconsecutive cells.
    for i, row in enumerate(grid):
        dy = 24 if i == 0 else -19
        col = INK if i == 0 else SEA
        edge(c, row[0], row[2], col)
        c.bezier(*row[0], 78, row[0][1] + dy, 160, row[0][1] + dy, *row[2])
    for j in range(3):
        top, mid, bottom = (row[j] for row in grid)
        col = INK if j == 0 else SEA
        dx = -28 if j == 0 else 28
        edge(c, top, bottom, col)
        c.bezier(*top, top[0] + dx, 91, mid[0] + dx, 45, *bottom)
    for i, row in enumerate(grid):
        for j, xy in enumerate(row):
            if i == j == 0:
                node(c, xy, "p", RUST)
            elif i * j == 0:
                node(c, xy, ("b" if i else "a") + str(i + j - 1), INK, 10)
            else:
                node(c, xy, f"{j - 1}{i - 1}", SEA, 11, MIST)

    pts = [(360, 127), (270, 20), (450, 20), (360, 58)]
    for i, j in combinations(range(4), 2):
        col = (SEA, RUST, INK)[(i ^ j) - 1]
        edge(c, pts[i], pts[j], col, 2)
    for i, p in enumerate(pts):
        node(c, p, i, INK, 10)
    for xy, tag in [((301, 84), "01"), ((419, 84), "02"), ((374, 96), "03"),
                    ((360, 8), "12"), ((311, 53), "13"), ((409, 53), "23")]:
        col = (SEA, RUST, INK)[(int(tag[0]) ^ int(tag[1])) - 1]
        label(c, xy, tag, col, 10)
    c.save()


def supports(work):
    c = figure(work, "supports", 101)
    for k, (cycles, counts) in enumerate([
        ([(0, 1, 3, 2), (4, 5, 7, 6), (8, 9, 11, 10)], (79, 328)),
        ([(0, 1, 3, 2), (4, 6, 11, 10), (5, 7, 9, 8)], (28, 104)),
    ]):
        for j, row in enumerate(cycles):
            x = 240 * k + 48 + j * 72
            pts = [(x - 18, 81), (x + 18, 81), (x + 18, 43), (x - 18, 43)]
            cycle(c, pts, SEA if k * j == 0 else RUST)
            for p, v in zip(pts, row):
                node(c, p, v, INK, 9)
        label(c, (240 * k + 120, 14), f"H{k + 1}      {counts[0]}  /  {counts[1]}", QUIET)
    c.save()


def six(work):
    c = figure(work, "six", 112)
    pts = [(31, 56), (80, 95), (160, 95), (209, 56), (160, 17), (80, 17)]
    cycle(c, pts)
    for p, t in zip(pts, ("x", "u", "v", "y", "v'", "u'")):
        node(c, p, t, INK if t in ("x", "y") else SEA, 10)
    # The rectangle x-c-y-d is one side of the prism.
    x, a, y, d = (277, 59), (329, 18), (445, 18), (393, 59)
    u, v = (308, 95), (424, 95)
    cycle(c, [x, a, y, d], SEA)
    for point, ends in [(u, [x, a]), (v, [y, d])]:
        for end in ends:
            edge(c, point, end)
    edge(c, u, v, RUST, 2)
    for p, t in zip((x, a, y, d, u, v), "xcyduv"):
        node(c, p, t, RUST if t in "uv" else INK, 10)
    c.save()


def tables(work):
    sys.path.insert(0, str(ROOT / "clique"))
    from witnesses import build, trace10

    raw = (ROOT / "clique" / "witnesses.txt").read_text(encoding="ascii")
    rows, tables, traces = [], [], set()
    names = ["01", "02", "03", "12", "13", "23"]
    for number, record in enumerate(raw.strip().split("\n\n"), 1):
        adj = build(record)  # Includes the check w^t (4I+A) w = -2.
        tr = trace10(adj)
        traces.add(tr)
        data = record.splitlines()
        if data[0] != f"case {number}":
            raise ValueError("unexpected case order")
        w = [int(t) for row in data[8:] for t in row.split()]
        s = sum(x * x for x in w)
        b = sum(w[i] * w[j] for i, j in combinations(range(51), 2) if adj[i] >> j & 1)
        rows.append(rf"{number} & {tr:,} & {s} & ${b}$ & ${4*s + 2*b}$ \\")
        tables.extend([rf"\casehead{{{number}}}", r"\begin{verbatim}"])
        for j in range(3):
            tables.append(f"{names[j]}   {data[j + 1]}           {names[j+3]}   {data[j + 4]}")
        tables.append("m    " + data[7])
        for j in (0, 17, 34):
            tables.append(f"w{j:02d}  " + " ".join(f"{v:2d}" for v in w[j:j+17]))
        tables.append(r"\end{verbatim}")
    if len(rows) != 4 or len(traces) != 4:
        raise ValueError("expected four different traces")
    rows.append(r"\bottomrule")
    (work / "minors.tex").write_text("\n".join(rows) + "\n", encoding="ascii")
    (work / "vectors.tex").write_text("\n".join(tables) + "\n", encoding="ascii")


def portable_text(source, target, pages=8):
    """Give readers without system Adobe-GB1 tables an explicit text map."""
    original = PdfReader(source)
    pdf = PdfWriter(clone_from=original)
    pdf.pdf_header = original.pdf_header
    fonts, codes = {}, set()
    for page in pdf.pages:
        chinese = set()
        for name, ref in page["/Resources"]["/Font"].items():
            font = ref.get_object()
            if "/ToUnicode" in font or font.get("/Encoding") != "/Identity-H":
                continue
            cid = font["/DescendantFonts"][0].get_object()["/CIDSystemInfo"]
            if (cid["/Registry"], cid["/Ordering"]) == ("Adobe", "GB1"):
                chinese.add(name)
                fonts[ref.idnum] = font
        active = False
        for args, op in page.get_contents().operations:
            if op == b"Tf":
                active = args[0] in chinese
            if active and op in (b"Tj", b"TJ"):
                for token in (args[0] if op == b"TJ" else args):
                    if isinstance(token, (str, bytes)):
                        data = token.original_bytes
                        codes.update(x[0] for x in iter_unpack(">H", data))
    if fonts:
        gb = CMapDB.get_unicode_map("Adobe-GB1")
        lines = ["/CIDInit /ProcSet findresource begin", "12 dict begin", "begincmap",
                 "/CIDSystemInfo << /Registry (Adobe) /Ordering (UCS) /Supplement 0 >> def",
                 "/CMapName /Adobe-Identity-UCS def", "/CMapType 2 def",
                 "1 begincodespacerange", "<0000> <FFFF>", "endcodespacerange"]
        ordered = sorted(codes)
        for start in range(0, len(ordered), 100):
            block = ordered[start:start + 100]
            lines.append(f"{len(block)} beginbfchar")
            for code in block:
                u = gb.get_unichr(code).encode("utf-16-be").hex().upper()
                lines.append(f"<{code:04X}> <{u}>")
            lines.append("endbfchar")
        lines.extend(["endcmap", "CMapName currentdict /CMap defineresource pop", "end", "end"])
        stream = DecodedStreamObject()
        stream.set_data(("\n".join(lines) + "\n").encode("ascii"))
        mapping = pdf._add_object(stream.flate_encode())
        for font in fonts.values():
            font[NameObject("/ToUnicode")] = mapping
        pdf.write(target)
    else:
        shutil.copyfile(source, target)
    doc = PdfReader(target)
    if len(doc.pages) != pages or len(doc.outline) != pages:
        raise SystemExit("Check page breaks and bookmarks.")
    for page, title in zip(doc.pages, doc.outline):
        if title.title not in page.extract_text():
            raise SystemExit("Check the text layer for " + title.title)


def build_supplement(folder, filename, preparations, pages=8):
    latex = shutil.which("xelatex")
    if latex is None:
        raise SystemExit("Install XeLaTeX with ctex and Fandol fonts.")
    args = [latex, "-halt-on-error", "-interaction=nonstopmode", "-file-line-error"]
    version = subprocess.check_output([latex, "--version"], stderr=subprocess.STDOUT,
                                      text=True, errors="replace")
    if "miktex" in version.lower():
        args.append("--disable-installer")
    env = os.environ.copy()
    if os.name == "nt":
        # MiKTeX fails if an executable rather than a directory is on PATH.
        env["PATH"] = os.pathsep.join(p for p in env["PATH"].split(os.pathsep)
                                      if p and os.path.isdir(p))
    env.setdefault("SOURCE_DATE_EPOCH", "1798502400")
    target = ROOT / "output" / "pdf" / filename
    with tempfile.TemporaryDirectory(prefix="conway-note-") as tmp:
        work = Path(tmp)
        for prepare in preparations:
            prepare(work)
        shutil.copyfile(folder / "note.tex", work / "note.tex")
        for _ in range(2):
            proc = subprocess.run(args + ["note.tex"], cwd=work, env=env,
                                  stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                  text=True, errors="replace")
            if proc.returncode:
                raise SystemExit(proc.stdout)
        log = (work / "note.log").read_text(encoding="utf-8", errors="replace")
        problems = [line for line in log.splitlines() if any(x in line for x in (
            "Overfull", "undefined references", "multiply defined", "Missing character:",
            "Font Warning:", "Rerun to get"))]
        lines = log.splitlines()
        warnings = {line + " " + lines[i + 1].strip() for i, line in enumerate(lines[:-1])
                    if line.startswith("LaTeX Warning:")}
        for warning in sorted(warnings):
            print(warning, file=sys.stderr)
        if problems:
            raise SystemExit("\n".join(problems))
        portable_text(work / "note.pdf", work / "portable.pdf", pages)
        target.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(work / "portable.pdf", target)
    print(target)


def main():
    build_supplement(HERE, "conway-four-lines-zh.pdf", (grids, supports, six, tables))


if __name__ == "__main__":
    main()
