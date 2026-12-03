# Compare the reconstructed illustrations with their reference renderings for "Finding most likely Delaunay triangulations of imprecise points is NP-hard".
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent


def digest(data):
    return hashlib.sha256(data).hexdigest()


def raster_digest(path):
    command = ["pdftoppm", "-r", "144", str(path.resolve())]
    image = subprocess.run(command, capture_output=True, check=True).stdout
    if not image.startswith(b"P6\n"):
        raise ValueError(f"No PPM image from {path}")
    return digest(image)


def drawing(path):
    lines = []
    for line in path.read_text(encoding="utf8").splitlines():
        line = line.strip()
        if line.startswith(r"\caption{"):
            break
        if not line or line.startswith(("%", r"\begin{figure}", r"\end{figure}")):
            continue
        if line == r"\centering" and not lines:
            continue
        lines.append(
            line.replace(r"\input{figures/figure_style}", r"\input{figure_style}")
        )
    return "\n".join(lines).encode("utf8")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--figures", type=Path, default=ROOT / "results/figures")
    parser.add_argument(
        "--paper-figures",
        type=Path,
        help="figures directory from the manuscript source",
    )
    args = parser.parse_args()
    reference = json.loads((ROOT / "figure-references.json").read_text(encoding="utf8"))
    for entry in reference["figures"]:
        name = entry["name"]
        output = args.figures / f"{name}.pdf"
        observed = raster_digest(output)
        if args.paper_figures is None:
            if observed != entry["ppm_sha256_at_144dpi"]:
                raise SystemExit(
                    f"{name}: reference raster differs. Use the renderer version in README or supply --paper-figures."
                )
        elif entry["kind"] == "external PDF":
            if observed != raster_digest(args.paper_figures / f"{name}.pdf"):
                raise SystemExit(
                    f"{name}: rebuilt and manuscript drawings differ at 144 dpi"
                )
        else:
            sources = [f"{name}.tex"]
            if name == "quantile":
                sources.append("figure_style.tex")
            for source in sources:
                if drawing(ROOT / "graphics" / source) != drawing(
                    args.paper_figures / source
                ):
                    raise SystemExit(
                        f"{name}: embedded TikZ instructions differ in {source}"
                    )
        print(f"{name}: OK")


if __name__ == "__main__":
    main()
