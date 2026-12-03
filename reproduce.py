# In "Finding most likely Delaunay triangulations of imprecise points is NP-hard", reconstruct the illustrations from their geometric data and the recorded Gaussian counts.
from pathlib import Path
import argparse
import json
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
GRAPHICS = ROOT / "graphics"
DATA = ROOT / "gaussian_sites" / "data"
sys.path[:0] = [str(GRAPHICS), str(DATA.parent)]


def read(path):
    return json.loads(path.read_text(encoding="utf8"))


def diagrams(output):
    preamble = r"""\documentclass[11pt,a4paper]{article}
\usepackage[T1]{fontenc}
\usepackage{lmodern,microtype,amsmath,amssymb,tikz,graphicx}
\usetikzlibrary{arrows.meta}
\usepackage[active,tightpage]{preview}
\PreviewEnvironment{tikzpicture}
\setlength\PreviewBorder{2pt}
\newcommand{\R}{\mathbb R}
\newcommand{\E}{\mathbb E}
\newcommand{\Prob}{\mathbb P}
\newcommand{\DT}{\operatorname{DT}}
\begin{document}
"""
    with tempfile.TemporaryDirectory() as temporary:
        work = Path(temporary)
        for source in sorted(GRAPHICS.glob("*.tex")):
            if source.stem == "figure_style":
                continue
            drawing = source.read_text(encoding="utf8")
            if r"\documentclass" not in drawing:
                if source.stem == "quantile":
                    header = preamble.replace(r"\PreviewEnvironment{tikzpicture}", "")
                    drawing = (
                        header
                        + r"\begin{preview}\begin{minipage}{156mm}\centering"
                        + "\n"
                        + drawing
                        + r"\end{minipage}\end{preview}\end{document}"
                    )
                else:
                    drawing = preamble + drawing + r"\end{document}"
            (work / "drawing.tex").write_text(drawing, encoding="utf8")
            process = subprocess.run(
                [
                    "pdflatex",
                    "-interaction=nonstopmode",
                    "-halt-on-error",
                    f"-output-directory={work}",
                    str(work / "drawing.tex"),
                ],
                cwd=GRAPHICS,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
            if process.returncode:
                raise RuntimeError(
                    f"{source.name}: {process.stdout.decode(errors='replace')[-4000:]}"
                )
            shutil.copyfile(
                work / "drawing.pdf", output / source.with_suffix(".pdf").name
            )


def build(group, output):
    if group == "density":
        from gaussian_opening import render

        render(read(DATA / "scene.json"), output)
    elif group == "gaussian":
        from completion import render_completion
        from k4_score import render_k4
        from realizations import render_realizations

        subprocess.run(
            [
                sys.executable,
                str(GRAPHICS / "four_site_comparison" / "build.py"),
                str(DATA / "frequencies.csv"),
                str(output),
            ],
            check=True,
        )
        render_completion(read(DATA / "completion.json"), output)
        render_k4(output)
        render_realizations(read(DATA / "scene.json"), output)
    elif group == "contacts":
        from probability_figures import (
            amplification,
            bounded_responses,
            relative_coupling,
        )
        from tail_encoding import tail_encoding

        diagrams(output)
        for render in (
            amplification,
            bounded_responses,
            relative_coupling,
            tail_encoding,
        ):
            render(output)
    elif group == "hull":
        subprocess.run(
            [
                sys.executable,
                str(ROOT / "gaussian_hulls/build_figures.py"),
                str(output),
            ],
            check=True,
        )


if __name__ == "__main__":
    groups = ("density", "gaussian", "contacts", "hull")
    parser = argparse.ArgumentParser()
    parser.add_argument("group", nargs="?", choices=(*groups, "all"), default="all")
    parser.add_argument("--output", type=Path, default=ROOT / "results" / "figures")
    args = parser.parse_args()
    destination = args.output.resolve()
    destination.mkdir(parents=True, exist_ok=True)
    for group in groups if args.group == "all" else (args.group,):
        build(group, destination)
