# In "How misleading can the centres be?", generate seeded Gaussian configurations and record their complete Delaunay-type counts.
from pathlib import Path
import argparse
import csv
import json
import os
import subprocess
import numpy as np
from summarize import read_counts, summarize, write_results

ROOT = Path(__file__).resolve().parent


def save_counts(path, records):
    temporary = path.with_suffix(".tmp")
    with temporary.open("w", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(
            ["sigma_index", "batch_index"] + [f"T{i}" for i in range(1, 11)]
        )
        writer.writerows([s, b, *records[s, b]] for s, b in sorted(records))
    os.replace(temporary, path)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--classifier", type=Path, required=True)
    parser.add_argument("--output", type=Path, default=Path("results/sampling"))
    parser.add_argument("--batches", type=int)
    parser.add_argument("--samples-per-batch", type=int)
    args = parser.parse_args()
    config = json.loads((ROOT / "data/experiment.json").read_text(encoding="utf-8"))
    if np.__version__ != config["numpy_version"]:
        raise ValueError(
            f"Install NumPy {config['numpy_version']} to reproduce the recorded generator."
        )
    if args.batches is not None:
        config["batches_per_scale"] = args.batches
    if args.samples_per_batch is not None:
        config["samples_per_batch"] = args.samples_per_batch
    if config["batches_per_scale"] < 1 or config["samples_per_batch"] < 1:
        raise ValueError("Batch and sample counts must be positive.")
    executable = args.classifier.resolve(strict=True)
    args.output.mkdir(parents=True, exist_ok=True)
    config_path = args.output / "experiment.json"
    if config_path.exists():
        stored = json.loads(config_path.read_text(encoding="utf-8"))
        if stored != config:
            raise ValueError("The output directory belongs to a different experiment.")
    else:
        config_path.write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
    counts_path = args.output / "batch_counts.csv"
    records = (
        read_counts(counts_path, config, complete=False) if counts_path.exists() else {}
    )
    centres = np.array(config["centres"])
    n = config["samples_per_batch"]
    for s, sigma in enumerate(config["sigmas"]):
        for b in range(config["batches_per_scale"]):
            if (s, b) in records:
                continue
            entropy = config["seed_prefix"] + [s, b]
            rng = np.random.Generator(np.random.PCG64(np.random.SeedSequence(entropy)))
            points = np.ascontiguousarray(
                centres + rng.standard_normal((n, 4, 2)) * sigma, dtype="<f8"
            )
            result = subprocess.run(
                [str(executable)], input=points.tobytes(), capture_output=True
            )
            if result.returncode or len(result.stdout) != n:
                raise RuntimeError(
                    f"Classifier failed: code={result.returncode}, output bytes={len(result.stdout)}, "
                    f"expected={n}, error={result.stderr.decode(errors='replace')}"
                )
            types = np.frombuffer(result.stdout, dtype=np.uint8)
            if np.any(types >= len(config["types"])):
                raise ValueError("The classifier returned an unknown type.")
            records[s, b] = np.bincount(types, minlength=10).tolist()
            save_counts(counts_path, records)
            print(
                f"sigma={sigma}: batch {b + 1}/{config['batches_per_scale']}",
                flush=True,
            )
    rows, confidence = summarize(config, records)
    write_results(args.output, rows, confidence)
    print(
        json.dumps(
            {"samples": 4 * n * config["batches_per_scale"], **confidence}, indent=2
        )
    )


if __name__ == "__main__":
    main()
