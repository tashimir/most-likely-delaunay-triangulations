# Check finite Delaunay geometries, probability enclosures, subset scores and sampling summaries.
from pathlib import Path
from collections import Counter
from fractions import Fraction
from itertools import combinations
import argparse
import json
import math
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT / "code"))
import certificate as probability_certificate
import summarize
from exact_geometry import integer_coordinates, orientation, incircle
from concrete_example import certificate
from four_site_plot import _canonical_points


def read(name):
    return json.loads((ROOT / name).read_text(encoding="utf-8"))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def geometry(points, faces, edges=None, hull=None):
    p = integer_coordinates(points)
    n = len(p)
    faces = [tuple(f) for f in faces]
    if not len(set(faces)) == len(faces):
        raise ValueError("Invalid finite triangulation: len(set(faces)) == len(faces)")
    if not all((tuple(sorted(f)) == f and len(set(f)) == 3 for f in faces)):
        raise ValueError(
            "Invalid finite triangulation: all((tuple(sorted(f)) == f and len(set(f)) == 3 for f in faces))"
        )
    if not {i for f in faces for i in f} == set(range(n)):
        raise ValueError(
            "Invalid finite triangulation: {i for f in faces for i in f} == set(range(n))"
        )
    incidence = Counter((tuple(sorted(e)) for f in faces for e in combinations(f, 2)))
    if not set(incidence.values()) <= {1, 2}:
        raise ValueError(
            "Invalid finite triangulation: set(incidence.values()) <= {1, 2}"
        )
    boundary = sorted((e for e, count in incidence.items() if count == 1))
    if not len(faces) == 2 * n - len(boundary) - 2:
        raise ValueError(
            "Invalid finite triangulation: len(faces) == 2 * n - len(boundary) - 2"
        )
    if not len(incidence) == 3 * n - len(boundary) - 3:
        raise ValueError(
            "Invalid finite triangulation: len(incidence) == 3 * n - len(boundary) - 3"
        )
    if edges is not None:
        if not sorted(incidence) == [tuple(e) for e in edges]:
            raise ValueError(
                "Invalid finite triangulation: sorted(incidence) == [tuple(e) for e in edges]"
            )
    if hull is not None:
        if not boundary == [tuple(e) for e in hull]:
            raise ValueError(
                "Invalid finite triangulation: boundary == [tuple(e) for e in hull]"
            )
    if not set(Counter((i for edge in boundary for i in edge)).values()) == {2}:
        raise ValueError(
            "Invalid finite triangulation: set(Counter((i for edge in boundary for i in edge)).values()) == {2}"
        )
    for a, b in boundary:
        signs = {orientation(p[a], p[b], p[c]) > 0 for c in range(n) if c not in (a, b)}
        if not len(signs) == 1:
            raise ValueError("Invalid finite triangulation: len(signs) == 1")
    empty_checks = 0
    for face in faces:
        a, b, c = (p[i] for i in face)
        turn = orientation(a, b, c)
        if not turn:
            raise ValueError("Invalid finite triangulation: turn")
        for j in set(range(n)) - set(face):
            if not turn * incircle(a, b, c, p[j]) < 0:
                raise ValueError(
                    "Invalid finite triangulation: turn * incircle(a, b, c, p[j]) < 0"
                )
            empty_checks += 1
    if not all(
        (orientation(*(p[i] for i in ids)) != 0 for ids in combinations(range(n), 3))
    ):
        raise ValueError(
            "Invalid finite triangulation: all((orientation(*(p[i] for i in ids)) != 0 for ids in combinations(range(n), 3)))"
        )
    if n == 4:
        if not incircle(*p) != 0:
            raise ValueError("Invalid finite triangulation: incircle(*p) != 0")
    return empty_checks


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path, default=ROOT / "results")
    args = parser.parse_args()
    probability = probability_certificate.verify()
    require(
        certificate() == read("data/concrete_counterexample_certificate.json"),
        "The exact plotting certificate changed.",
    )
    scene = read("data/scene.json")
    checks = geometry(
        scene["centres"],
        scene["centre_faces"],
        scene["centre_edges"],
        scene["centre_hull_edges"],
    )
    edge_changes = []
    base_edges = {tuple(edge) for edge in scene["centre_edges"]}
    for sample in scene["samples"]:
        checks += geometry(
            sample["points"], sample["faces"], sample["edges"], sample["hull_edges"]
        )
        edges = {tuple(edge) for edge in sample["edges"]}
        edge_changes.append(
            {
                "added": len(edges - base_edges),
                "removed": len(base_edges - edges),
                "shared": len(edges & base_edges),
            }
        )
    completion = read("data/completion.json")
    require(
        incircle(*integer_coordinates(completion["base_points"])[:4]) == 0,
        "The base cell is not cocircular.",
    )
    for variant in completion["variants"]:
        checks += geometry(
            variant["points"], variant["faces"], variant["edges"], variant["hull_edges"]
        )
        require(
            len(variant["faces"]) == 9 and len(variant["hull_edges"]) == 3,
            "The completed cell has unexpected faces or hull.",
        )
    faces = [
        set(tuple(face) for face in variant["faces"])
        for variant in completion["variants"]
    ]
    require(
        len(faces[0] & faces[1]) == 7,
        "The completion does not have seven common faces.",
    )
    require(
        len(faces[0] - faces[1]) == len(faces[1] - faces[0]) == 2,
        "The cell alternatives differ in more than one diagonal.",
    )
    k4 = read("data/k4_score_certificate.json")
    scores = [Fraction(29, 32) * k - math.comb(k, 2) for k in range(5)]
    require(
        scores
        == [Fraction(value) for value in k4["displayed_specialization"]["score_by_k"]],
        "The displayed K4 scores disagree.",
    )
    subsets = k4["all_16_subsets"]
    require(
        len(subsets) == 16 and scores.index(max(scores)) == 1,
        "The K4 maximum is incorrect.",
    )
    require(
        len({tuple(row["selected_labels"]) for row in subsets}) == 16,
        "The K4 subset list has duplicates.",
    )
    for row in subsets:
        k = len(row["selected_labels"])
        require(
            Fraction(row["score"]) == scores[k]
            and row["selected_edges"] == math.comb(k, 2),
            "A K4 subset has an incorrect score.",
        )
    config = read("data/experiment.json")
    records = summarize.read_counts(ROOT / "data/batch_counts.csv", config)
    rows, confidence = summarize.summarize(config, records)
    summarize.compare(rows, ROOT / "data/frequencies.csv")
    glyphs = 0
    for type_id in config["types"]:
        faces = [[int(index) for index in face] for face in type_id.split("|")]
        glyphs += geometry(_canonical_points(faces), faces)
    args.output.mkdir(parents=True, exist_ok=True)
    result = {
        "exact_empty_circle_checks": checks,
        "gaussian_realization_edge_changes": edge_changes,
        "probability_certificate": probability,
        "k4_subsets_checked": len(subsets),
        "sampling_batches": len(records),
        "sampling_configurations": sum(sum(counts) for counts in records.values()),
        "frequency_entries": len(rows),
        "confidence": confidence,
        "four_site_glyph_empty_circle_checks": glyphs,
        "scope": "Finite geometric and numerical checks of the supplied examples and recorded counts. The mathematical arguments in the articles establish the general results.",
    }
    (args.output / "verification.json").write_text(
        json.dumps(result, indent=2) + "\n", encoding="utf-8"
    )
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
