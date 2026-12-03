# In "The most probable convex hull", draw the boundary caps and the relative ideal hull probability at attainable weights.
import argparse
from pathlib import Path
from shutil import copyfile
from subprocess import run
from tempfile import TemporaryDirectory

from check_nested_caps import validate_caps
from score_data import score_coordinates


def main():
    parser = argparse.ArgumentParser(description="Draw the Gaussian hull and its ideal score.")
    parser.add_argument("output", type=Path)
    output = parser.parse_args().output.resolve()
    output.mkdir(parents=True, exist_ok=True)
    validate_caps()
    sources = Path(__file__).resolve().parent
    with TemporaryDirectory() as workdir:
        work = Path(workdir)
        (work / "score_coordinates.tex").write_text(score_coordinates(), encoding="ascii")
        for name in ("hull_caps", "hull_score"):
            copyfile(sources / f"{name}.tex", work / f"{name}.tex")
            run(
                ["pdflatex", "-no-shell-escape", "-interaction=batchmode", "-halt-on-error", f"{name}.tex"],
                cwd=work,
                check=True,
            )
            copyfile(work / f"{name}.pdf", output / f"{name}.pdf")


if __name__ == "__main__":
    main()
