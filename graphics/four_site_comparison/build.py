# In "How misleading can the centres be?", draw the certified four-site comparison and the sampled triangulation frequencies.
import argparse
import csv
import shutil
import subprocess
import tempfile
from collections import defaultdict
from decimal import Decimal, ROUND_HALF_UP
from pathlib import Path


def make_rows(frequencies):
    observations = defaultdict(dict)
    with frequencies.open(newline="", encoding="utf-8-sig") as stream:
        for row in csv.DictReader(stream):
            scale, kind = row["sigma"], row["type_id"]
            if int(row["N"]) != 4_000_000 or kind in observations[scale]:
                raise ValueError(f"Unexpected denominator or duplicate type at sigma={scale}")
            observations[scale][kind] = int(row["count"])
    scales = ("0.01", "0.035", "0.18", "0.4")
    if observations.keys() != set(scales):
        raise ValueError("Unexpected set of noise scales")
    rows = []
    for index, scale in enumerate(scales):
        counts = observations[scale]
        total = sum(counts.values())
        if total != 4_000_000 or len(counts) != 10:
            raise ValueError(f"Incomplete counts at sigma={scale}")
        centre, flip = counts["013|123"], counts["012|023"]
        arguments = [scale, str(index)]
        for count in (centre, flip, total - centre - flip):
            percentage = Decimal(100) * Decimal(count) / total
            printed = str(percentage.quantize(Decimal(".01"), rounding=ROUND_HALF_UP)) if count else "0"
            arguments.extend([str(percentage), printed])
        rows.append(r"\frequencyrow" + "".join("{" + value + "}" for value in arguments))
    return "\n".join(rows) + "\n"


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("frequencies", type=Path)
    parser.add_argument("output_directory", type=Path)
    args = parser.parse_args()
    source = Path(__file__).with_name("comparison.tex")
    with tempfile.TemporaryDirectory() as name:
        work = Path(name)
        shutil.copyfile(source, work / source.name)
        (work / "four_site_counts.tex").write_text(make_rows(args.frequencies), encoding="ascii")
        run = subprocess.run(
            ["pdflatex", "-no-shell-escape", "-halt-on-error", "-interaction=nonstopmode",
             "-jobname=concrete_counterexample", source.name],
            cwd=work, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        if run.returncode:
            raise SystemExit(run.stdout.decode(errors="replace"))
        args.output_directory.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(work / "concrete_counterexample.pdf", args.output_directory / "concrete_counterexample.pdf")


if __name__ == "__main__":
    main()
