# Reconstruct the scientific illustrations from their data, equations and geometric drawings.
from pathlib import Path
from itertools import combinations
import argparse
import hashlib
import json
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "code"))
import amplification
import concrete_example
import four_site_plot
import gaussian_scene
import k4_score
import mechanisms
import realizations
import realizations_horizontal
import summarize


def read(path):
    return json.loads(Path(path).read_text(encoding="utf-8"))


def sampling_data():
    config = read(ROOT / "data/experiment.json")
    records = summarize.read_counts(ROOT / "data/batch_counts.csv", config)
    rows, confidence = summarize.summarize(config, records)
    summarize.compare(rows, ROOT / "data/frequencies.csv")
    catalogue = []
    for type_id in config["types"]:
        faces = [[int(i) for i in face] for face in type_id.split("|")]
        catalogue.append(
            {
                "type_id": type_id,
                "faces": faces,
                "hull_size": 4 if len(faces) == 2 else 3,
            }
        )
    centre_faces = catalogue[0]["faces"]
    return {
        "centres": config["centres"],
        "centre_faces": centre_faces,
        "centre_edges": sorted(
            {edge for face in centre_faces for edge in combinations(face, 2)}
        ),
        "centre_type": config["types"][0],
        "complete_type_catalogue": catalogue,
        "runs": [
            {"sigma": sigma, "histogram": rows[10 * index : 10 * (index + 1)]}
            for index, sigma in enumerate(config["sigmas"])
        ],
        "seed": config["seed_prefix"][0],
        "samples_per_sigma": config["samples_per_batch"] * config["batches_per_scale"],
        "sigma_grid": config["sigmas"],
        "confidence": confidence,
    }


def render_tikz(source, output, coordinate_unit_cm=None):
    preamble = r"""\documentclass[11pt,varwidth=156mm,border=2pt]{standalone}
\usepackage[T1]{fontenc}
\usepackage{lmodern,amsmath,amssymb,tikz,graphicx}
\usetikzlibrary{arrows.meta}
\newcommand{\R}{\mathbb R}
\newcommand{\E}{\mathbb E}
\newcommand{\Prob}{\mathbb P}
\newcommand{\DT}{\operatorname{DT}}
\begin{document}
"""
    drawing = source.read_text(encoding="utf-8").split(r"\caption", 1)[0]
    drawing = re.sub(r"\\begin\{figure\}(?:\[[^\]]*\])?", "", drawing, count=1)
    drawing = drawing.replace(r"\end{figure}", "")
    drawing = re.sub(
        r"\\input\{(?:figures/)?figure_style\}",
        r"\\input{figures/common/figure_style}",
        drawing,
    )
    if coordinate_unit_cm is not None:
        drawing, changed = re.subn(
            r"x=[0-9.]+cm,y=[0-9.]+cm",
            f"x={coordinate_unit_cm:.2f}cm,y={coordinate_unit_cm:.2f}cm",
            drawing,
            count=1,
        )
        if changed != 1:
            raise ValueError(f"Cannot set coordinate units in {source.name}.")
    if re.search(r"\\(?:ref|eqref|cite)\{", drawing):
        raise ValueError(f"A drawing depends on article numbering: {source.name}.")
    target = output / source.name
    target.write_text(preamble + drawing + "\n\\end{document}\n", encoding="utf-8")
    result = subprocess.run(
        [
            "pdflatex",
            "-interaction=nonstopmode",
            "-halt-on-error",
            "-output-directory",
            str(output),
            str(target),
        ],
        cwd=ROOT,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        errors="replace",
    )
    if result.returncode:
        raise RuntimeError(f"LaTeX failed for {source.name}:\n{result.stdout[-4000:]}")
    subprocess.run(
        [
            "pdftoppm",
            "-singlefile",
            "-r",
            "200",
            "-png",
            str(target.with_suffix(".pdf")),
            str(target.with_suffix("")),
        ],
        check=True,
    )


def render_surfaces(output, width, reuse):
    scene = output / "scene"
    surfaces = scene / "surfaces"
    scene.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(ROOT / "data/scene.json", scene / "scene.json")
    expected = {
        "scene_sha256": hashlib.sha256((scene / "scene.json").read_bytes()).hexdigest(),
        "width": width,
        "meridians": 8,
        "generator_sha256": {
            name: hashlib.sha256((ROOT / "code" / name).read_bytes()).hexdigest()
            for name in (
                "ray_scene.py",
                "ray_surfaces.py",
                "xy_envelope.py",
            )
        },
    }
    receipt = surfaces / "parameters.json"
    files = ["scene_soft.png", "scene_soft.json", "xy_envelope.png", "xy_envelope.json"]
    if reuse:
        if (
            not receipt.is_file()
            or read(receipt) != expected
            or not all((surfaces / name).is_file() for name in files)
        ):
            raise ValueError(
                "No complete surface reconstruction matches these parameters. Run without --reuse-surfaces first."
            )
    else:
        subprocess.run(
            [
                sys.executable,
                str(ROOT / "code/ray_scene.py"),
                str(scene / "scene.json"),
                str(surfaces),
                "--width",
                str(width),
                "--meridians",
                "8",
            ],
            check=True,
        )
        subprocess.run(
            [
                sys.executable,
                str(ROOT / "code/xy_envelope.py"),
                str(scene / "scene.json"),
                str(surfaces),
            ],
            check=True,
        )
        receipt.write_text(json.dumps(expected, indent=2) + "\n", encoding="utf-8")
    return scene


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=ROOT / "results")
    parser.add_argument(
        "--layout", choices=["all", "stacked", "horizontal"], default="all"
    )
    parser.add_argument("--surface-width", type=int, default=3400)
    parser.add_argument("--reuse-surfaces", action="store_true")
    args = parser.parse_args()
    if args.surface_width < 200:
        raise ValueError("Use a surface width of at least 200 pixels.")
    output = args.output.resolve()
    common = output / "figures/common"
    common.mkdir(parents=True, exist_ok=True)
    layouts = ["stacked", "horizontal"] if args.layout == "all" else [args.layout]
    scene = render_surfaces(output, args.surface_width, args.reuse_surfaces)
    concrete_example.render(concrete_example.certificate(), common)
    mechanisms.render_completion(read(ROOT / "data/completion.json"), common)
    mechanisms.render_responses(common)
    mechanisms.render_tail(common)
    k4_score.render_k4(common)
    amplification.render(common)
    four_site_plot.render_four_site(sampling_data(), common)
    for source in sorted((ROOT / "figures/common").glob("*.tex")):
        if source.stem != "figure_style":
            render_tikz(source, common)
    catalogue = read(ROOT / "figures/figures.json")
    for layout in layouts:
        target = output / "figures" / layout
        target.mkdir(parents=True, exist_ok=True)
        gaussian_scene.render(scene, target, layout)
        if layout == "stacked":
            realizations.render_realizations(read(ROOT / "data/scene.json"), target)
        else:
            realizations_horizontal.render(ROOT / "data/scene.json", target)
            for entry in catalogue:
                if "horizontal_coordinate_unit_cm" in entry:
                    render_tikz(
                        ROOT / "figures/common" / f"{entry['id']}.tex",
                        target,
                        entry["horizontal_coordinate_unit_cm"],
                    )
        for entry in catalogue:
            folder = target if "layouts" in entry else common
            if not (folder / f"{entry['id']}.pdf").is_file():
                raise ValueError(f"Missing illustration: {entry['title']} ({layout}).")
    print(
        json.dumps(
            {
                "scientific_illustrations": len(catalogue),
                "layouts": layouts,
                "surface_width": args.surface_width,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
