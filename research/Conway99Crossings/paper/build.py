"""Build a fresh PDF in a temporary directory using ReportLab and pdfLaTeX."""
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile


def main():
    here = Path(__file__).resolve().parent
    target = here.parent / "output" / "pdf" / "conway-crossings.pdf"
    latex = shutil.which("pdflatex")
    if latex is None:
        raise SystemExit("Install pdfLaTeX and put it on PATH.")
    version = subprocess.check_output([latex, "--version"], text=True, errors="replace")
    args = [latex, "-halt-on-error", "-interaction=nonstopmode", "-file-line-error"]
    if "miktex" in version.lower():
        args.append("--disable-installer")
    env = os.environ.copy()
    env.setdefault("SOURCE_DATE_EPOCH", "1798416000")
    with tempfile.TemporaryDirectory(prefix="crossings-") as work:
        for source in here.glob("*.tex"):
            shutil.copyfile(source, Path(work) / source.name)
        subprocess.run([sys.executable, "-B", str(here / "draw.py")],
                       cwd=work, env=env, check=True)
        for _ in range(3):
            result = subprocess.run(args + ["main.tex"], cwd=work, env=env,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                    text=True, errors="replace")
            if result.returncode:
                raise SystemExit(result.stdout)
        log = (Path(work) / "main.log").read_text(encoding="utf-8", errors="replace")
        problems = [line for line in log.splitlines() if any(x in line for x in (
            "Overfull", "undefined references", "LaTeX Warning:", "Font Warning:"))]
        if problems:
            raise SystemExit("\n".join(problems))
        target.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(Path(work) / "main.pdf", target)
    print(target)


if __name__ == "__main__":
    main()
