# In "How misleading can the centres be?", recalculate four-site frequencies and confidence intervals from batch counts.
from pathlib import Path
import argparse
import csv
import json
import math
import statistics

ROOT = Path(__file__).resolve().parent
FIELDS = [
    "sigma",
    "type_label",
    "type_id",
    "count",
    "N",
    "frequency",
    "percent",
    "wilson95_lower",
    "wilson95_upper",
    "hoeffding95_simultaneous_lower",
    "hoeffding95_simultaneous_upper",
]


def read_counts(path, config, complete=True):
    with path.open(encoding="utf-8", newline="") as stream:
        reader = csv.DictReader(stream)
        expected_fields = ["sigma_index", "batch_index"] + [
            f"T{i}" for i in range(1, 11)
        ]
        if reader.fieldnames != expected_fields:
            raise ValueError("Unexpected batch-count columns.")
        records = {}
        for row in reader:
            s, b = int(row["sigma_index"]), int(row["batch_index"])
            counts = [int(row[f"T{i}"]) for i in range(1, 11)]
            if not (0 <= s < 4 and 0 <= b < config["batches_per_scale"]):
                raise ValueError("Batch index outside the configured experiment.")
            if (s, b) in records or min(counts) < 0:
                raise ValueError("Duplicate batch or negative count.")
            if sum(counts) != config["samples_per_batch"]:
                raise ValueError("Batch counts do not sum to the sample size.")
            records[s, b] = counts
    if complete and len(records) != 4 * config["batches_per_scale"]:
        raise ValueError("The experiment is incomplete.")
    return records


def summarize(config, records):
    n = config["samples_per_batch"] * config["batches_per_scale"]
    error = math.sqrt(math.log(1600) / (2 * n))
    z = statistics.NormalDist().inv_cdf(0.975)
    rows = []
    for s, sigma in enumerate(config["sigmas"]):
        counts = [
            sum(records[s, b][t] for b in range(config["batches_per_scale"]))
            for t in range(10)
        ]
        for t, count in enumerate(counts):
            probability = count / n
            centre = (probability + z * z / (2 * n)) / (1 + z * z / n)
            radius = z * math.sqrt(
                probability * (1 - probability) / n + z * z / (4 * n * n)
            )
            radius /= 1 + z * z / n
            values = [
                sigma,
                f"T{t + 1}",
                config["types"][t],
                count,
                n,
                probability,
                100 * probability,
                0.0 if count == 0 else max(0, centre - radius),
                1.0 if count == n else min(1, centre + radius),
                max(0, probability - error),
                min(1, probability + error),
            ]
            rows.append(dict(zip(FIELDS, values)))
    confidence = {
        "samples_per_scale": n,
        "simultaneous_95_error_for_40_frequencies": error,
        "zero_count_upper_separate_95_family": -math.expm1(math.log(0.05 / 40) / n),
    }
    return rows, confidence


def write_results(output, rows, confidence):
    output.mkdir(parents=True, exist_ok=True)
    with (output / "frequencies.csv").open("w", encoding="utf-8", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=FIELDS)
        writer.writeheader()
        writer.writerows(rows)
    (output / "confidence.json").write_text(
        json.dumps(confidence, indent=2) + "\n", encoding="utf-8"
    )


def compare(rows, path):
    with path.open(encoding="utf-8", newline="") as stream:
        stored = list(csv.DictReader(stream))
    if len(stored) != len(rows):
        raise ValueError("The reference table has the wrong number of rows.")
    for expected, actual in zip(rows, stored):
        if set(actual) != set(FIELDS):
            raise ValueError("The reference table has unexpected columns.")
        for key, value in expected.items():
            if key in ("type_label", "type_id"):
                valid = actual[key] == value
            elif key in ("count", "N"):
                valid = int(actual[key]) == value
            else:
                valid = (
                    math.isfinite(float(actual[key]))
                    and abs(float(actual[key]) - value) < 1e-13
                )
            if not valid:
                raise ValueError(
                    f"Reference mismatch in {key}: {actual[key]} versus {value}."
                )


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--data", type=Path, default=ROOT / "data")
    parser.add_argument("--output", type=Path, default=Path("results"))
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    config = json.loads((args.data / "experiment.json").read_text(encoding="utf-8"))
    records = read_counts(args.data / "batch_counts.csv", config)
    rows, confidence = summarize(config, records)
    if args.check:
        compare(rows, args.data / "frequencies.csv")
    write_results(args.output, rows, confidence)
    print(
        json.dumps(
            {"batches": len(records), "frequencies": len(rows), **confidence}, indent=2
        )
    )


if __name__ == "__main__":
    main()
