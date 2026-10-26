# Draw the ten four-site Delaunay types and their observed frequencies.
from __future__ import annotations
from collections import Counter
from decimal import Decimal, ROUND_HALF_UP
import itertools
import json
from pathlib import Path
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import latex_style
from matplotlib.colors import LinearSegmentedColormap, Normalize
from matplotlib.patches import Circle, Polygon
import numpy as np
from exact_geometry import integer_coordinates, orientation, incircle

INK = "#263337"
MUTED = "#69757A"
IDENTITY = ("#286F8B", "#AF7728", "#955C76", "#347E68")


def _incidences(faces):
    edges = Counter(
        (
            tuple(sorted(edge))
            for face in faces
            for edge in itertools.combinations(face, 2)
        )
    )
    return (
        sorted(edges),
        sorted((edge for edge, count in edges.items() if count == 1)),
    )


def _canonical_points(faces):
    points = np.zeros((4, 2))
    if len(faces) == 2:
        u, v = sorted(set(faces[0]) & set(faces[1]))
        a, b = sorted(set(range(4)) - {u, v})
        points[u], points[v] = ([-0.7, 0], [0.7, 0])
        points[a], points[b] = ([0, 1.1], [0, -1.0])
    else:
        inside = next(iter(set.intersection(*(set(face) for face in faces))))
        outer = sorted(set(range(4)) - {inside})
        points[inside] = [0.02, -0.02]
        for label, coordinate in zip(outer, ((-1, -0.65), (1, -0.65), (0, 1))):
            points[label] = coordinate
    return points


def _check_type(points, faces):
    exact = integer_coordinates(points)
    checks = 0
    for face in faces:
        a, b, c = (exact[i] for i in face)
        turn = orientation(a, b, c)
        if turn == 0:
            raise AssertionError("Degenerate type representative")
        for i in set(range(4)) - set(face):
            if turn * incircle(a, b, c, exact[i]) >= 0:
                raise AssertionError(
                    "Type representative violates strict empty-circle condition"
                )
            checks += 1
    return checks


def _representative(data, entry):
    if entry["type_id"] == data["centre_type"]:
        points = np.asarray(data["centres"], dtype=float)
        origin = {"source": "fixed_centres"}
    elif entry["type_id"] == "012|023":
        points = np.asarray(data["centres"], dtype=float).copy()
        points[2, 1] = 0.97
        origin = {
            "source": "constructed_representative",
            "construction": "The C-coordinate is (1,0.97), producing the alternative diagonal of the same labelled hull.",
        }
    else:
        points, origin = (
            _canonical_points(entry["faces"]),
            {
                "source": "constructed_representative",
                "reason": "Well-spaced canonical geometry makes all labels and faces readable.",
            },
        )
    checks = _check_type(points, entry["faces"])
    return (
        points,
        {
            **origin,
            "points": points.tolist(),
            "exact_integer_empty_circle_checks": checks,
        },
    )


def _draw_glyph(ax, points, faces, title):
    points = np.asarray(points, float)
    midpoint = (points.min(axis=0) + points.max(axis=0)) / 2
    points = (points - midpoint) / np.ptp(points, axis=0).max()
    edges, hull = _incidences(faces)
    for face in faces:
        ax.add_patch(
            Polygon(points[list(face)], closed=True, fc="#EFF2F1", ec="none", zorder=0)
        )
    for u, v in edges:
        ax.plot(
            points[[u, v], 0],
            points[[u, v], 1],
            color=INK,
            lw=0.8 if (u, v) in hull else 0.7,
            solid_capstyle="round",
            zorder=1,
        )
    centroid = points.mean(axis=0)
    for i, point in enumerate(points):
        ax.plot(*point, "o", ms=3.0, color=IDENTITY[i], mec="white", mew=0.35, zorder=4)
        direction = point - centroid
        offset = 0.175
        if np.linalg.norm(direction) < 0.12:
            offset = 0.14
            angles = sorted(
                (
                    np.arctan2(*(points[j] - point)[::-1])
                    for u, v in edges
                    if i in (u, v)
                    for j in (u, v)
                    if j != i
                )
            )
            gaps = [
                ((angles[(k + 1) % len(angles)] - angles[k]) % (2 * np.pi), angles[k])
                for k in range(len(angles))
            ]
            width, start = max(gaps)
            middle = start + width / 2
            direction = np.array([np.cos(middle), np.sin(middle)])
        direction /= np.linalg.norm(direction)
        label = point + offset * direction
        ax.text(
            *label,
            "$" + "ABCD"[i] + "$",
            ha="center",
            va="center",
            fontsize=7.3,
            color=INK,
            zorder=3,
        )
    ax.set(xlim=(-0.76, 0.76), ylim=(-0.76, 0.76))
    ax.set_aspect("equal")
    ax.axis("off")
    ax.set_title(title, fontsize=8.0, pad=3.0)


def _percentage(value):
    if value == 0:
        return "$-$"
    percentage = Decimal(str(value)) * 100
    if percentage < 0.01:
        return str(percentage.quantize(Decimal("0.0001"), rounding=ROUND_HALF_UP))
    if percentage < 0.1:
        return str(percentage.quantize(Decimal("0.001"), rounding=ROUND_HALF_UP))
    return str(percentage.quantize(Decimal("0.01"), rounding=ROUND_HALF_UP))


def render_four_site(data, out_dir):
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    catalogue = data["complete_type_catalogue"]
    by_id = {row["type_id"]: row for row in catalogue}
    unused, reference_hull = _incidences(data["centre_faces"])
    same_hull = [
        row for row in catalogue if _incidences(row["faces"])[1] == reference_hull
    ]
    same_hull.sort(
        key=lambda row: (row["type_id"] != data["centre_type"], row["type_id"])
    )
    rest_convex = [
        row for row in catalogue if row["hull_size"] == 4 and row not in same_hull
    ]
    interiors = [row for row in catalogue if row["hull_size"] == 3]
    ordered = same_hull + rest_convex + interiors
    if len(ordered) != 10 or len(same_hull) != 2:
        raise AssertionError(
            "The figure requires the ten generic four-site types and two refinements of the centre hull"
        )
    values = np.array(
        [
            [
                next(
                    (
                        item["frequency"]
                        for item in run["histogram"]
                        if item["type_id"] == entry["type_id"]
                    )
                )
                for entry in ordered
            ]
            for run in data["runs"]
        ]
    )
    metadata = {
        "figure": "four_site_types",
        "size_inches": [6.25, 4.65],
        "seed": data["seed"],
        "samples_per_sigma": data["samples_per_sigma"],
        "sigma_grid": data["sigma_grid"],
        "type_labels": [],
        "frequency_matrix": values.tolist(),
        "colour_normalization": "Linear Normalize(vmin=0,vmax=1); colourbar and cell labels report percentages. A light blue ramp keeps pure black values readable over every cell.",
        "glyph_normalization": "Uniform scale and translation preserve all angles, incidences and Delaunay faces within each representative. Different glyphs have independent scales.",
        "contours": "Circles of radii sigma and 2 sigma for sigma=0.18, displayed only in the input inset",
        "zero_convention": "A dash means no occurrence; all positive frequencies are printed as positive numbers",
        "confidence": data["confidence"],
    }
    with plt.rc_context(
        {
            "font.family": "serif",
            "font.serif": [],
            "mathtext.fontset": "cm",
            "font.size": 9,
            "pdf.fonttype": 42,
            "ps.fonttype": 42,
            "text.color": INK,
            "savefig.facecolor": "white",
        }
    ):
        fig = plt.figure(figsize=(6.25, 4.65), facecolor="white")
        fig.text(0.035, 0.973, "(a) Fixed centres", fontsize=9.5, va="top")
        fig.text(0.275, 0.973, "(b) Complete labelled types", fontsize=9.5, va="top")
        centres_ax = fig.add_axes([0.035, 0.565, 0.21, 0.32])
        centres = np.asarray(data["centres"], float)
        for i, point in enumerate(centres):
            centres_ax.add_patch(
                Circle(point, 0.36, fc=IDENTITY[i], ec="none", alpha=0.055)
            )
            centres_ax.add_patch(
                Circle(point, 0.18, fc=IDENTITY[i], ec="none", alpha=0.16)
            )
            centres_ax.add_patch(
                Circle(
                    point,
                    0.36,
                    fill=False,
                    ec=IDENTITY[i],
                    lw=0.45,
                    ls=(0, (2.5, 1.6)),
                    alpha=0.75,
                )
            )
            centres_ax.add_patch(
                Circle(point, 0.18, fill=False, ec=IDENTITY[i], lw=0.5, alpha=0.75)
            )
        for u, v in data["centre_edges"]:
            centres_ax.plot(
                centres[[u, v], 0], centres[[u, v], 1], color=MUTED, lw=0.6, zorder=2
            )
        for i, point in enumerate(centres):
            centres_ax.plot(
                *point, "o", ms=4, color=IDENTITY[i], mec="white", mew=0.5, zorder=4
            )
            direction = point - centres.mean(axis=0)
            direction /= np.linalg.norm(direction)
            centres_ax.text(
                *point + 0.27 * direction,
                "$" + "ABCD"[i] + "$",
                color=INK,
                fontsize=8.5,
                ha="center",
                va="center",
                zorder=3,
            )
        centres_ax.set(xlim=(-0.4, 1.4), ylim=(-0.4, 1.43))
        centres_ax.set_aspect("equal")
        centres_ax.axis("off")
        fig.text(
            0.14,
            0.53,
            "Radii $\\sigma$ and $2\\sigma$, $\\sigma=0.18$",
            ha="center",
            fontsize=8,
        )
        fig.text(0.275, 0.91, "Four hull vertices", fontsize=8.4, color=MUTED)
        fig.text(0.275, 0.655, "Three hull vertices", fontsize=8.4, color=MUTED)
        for j, entry in enumerate(ordered):
            if j < 6:
                x, y, width = (0.271 + j * 0.118, 0.69, 0.112)
            else:
                x, y, width = (0.304 + (j - 6) * 0.171, 0.44, 0.138)
            ax = fig.add_axes([x, y, width, 0.16])
            points, origin = _representative(data, entry)
            _draw_glyph(ax, points, entry["faces"], f"$T_{{{j + 1}}}$")
            metadata["type_labels"].append(
                {
                    "figure_label": f"T{j + 1}",
                    "type_id": entry["type_id"],
                    "faces": entry["faces"],
                    "hull_size": entry["hull_size"],
                    "glyph": origin,
                }
            )
        fig.text(0.035, 0.415, "(c) Observed frequency (%)", fontsize=9.5, va="top")
        draws = f"{data['samples_per_sigma']:,}".replace(",", "\\,")
        fig.text(
            0.975,
            0.415,
            f"${draws}$ realizations per scale",
            ha="right",
            va="top",
            fontsize=8.5,
        )
        matrix_ax = fig.add_axes([0.125, 0.115, 0.85, 0.205])
        cmap = LinearSegmentedColormap.from_list(
            "mass_teal", ["#FFFFFF", "#ECF4F5", "#C1DADE", "#99BEC7", "#8AA5AE"]
        )
        norm = Normalize(vmin=0, vmax=1)
        image = matrix_ax.imshow(
            values, cmap=cmap, norm=norm, interpolation="nearest", aspect="auto"
        )
        for i in range(values.shape[0]):
            for j in range(values.shape[1]):
                matrix_ax.text(
                    j,
                    i,
                    _percentage(values[i, j]),
                    ha="center",
                    va="center",
                    fontsize=8.0,
                    color="#000000",
                )
        matrix_ax.set_xticks(
            range(10), [f"$T_{{{j + 1}}}$" for j in range(10)], fontsize=8.7
        )
        matrix_ax.xaxis.tick_top()
        matrix_ax.set_yticks(
            range(len(data["runs"])),
            [f"{row['sigma']:g}" for row in data["runs"]],
            fontsize=8.5,
        )
        matrix_ax.set_ylabel("$\\sigma$", fontsize=10, rotation=0, labelpad=12)
        matrix_ax.tick_params(axis="both", length=0, pad=6)
        matrix_ax.set_xticks(np.arange(-0.5, 10, 1), minor=True)
        matrix_ax.set_yticks(np.arange(-0.5, len(data["runs"]), 1), minor=True)
        matrix_ax.grid(which="minor", color="#D3DCDE", lw=0.55)
        matrix_ax.tick_params(which="minor", length=0)
        matrix_ax.axvline(5.5, color="#74898F", lw=1.2)
        for spine in matrix_ax.spines.values():
            spine.set_color("#B7C5C8")
            spine.set_linewidth(0.65)
        colour_ax = fig.add_axes([0.54, 0.05, 0.435, 0.022])
        bar = fig.colorbar(
            image,
            cax=colour_ax,
            orientation="horizontal",
            ticks=[0, 0.25, 0.5, 0.75, 1.0],
        )
        bar.ax.set_xticklabels(["0", "25", "50", "75", "100"], fontsize=7.7)
        bar.ax.tick_params(length=2.5, width=0.5, pad=2)
        bar.outline.set_linewidth(0.5)
        fig.text(
            0.035, 0.06, "A dash denotes no occurrence.", fontsize=8.2, va="center"
        )
        fig.savefig(out_dir / "four_site_types.pdf", dpi=400)
        fig.savefig(out_dir / "four_site_types.png", dpi=300)
        plt.close(fig)
    (out_dir / "four_site_types_metadata.json").write_text(
        json.dumps(metadata, indent=2) + "\n", encoding="utf-8"
    )
    return metadata


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input_json")
    parser.add_argument("output_dir")
    args = parser.parse_args()
    render_four_site(
        json.loads(Path(args.input_json).read_text(encoding="utf-8")), args.output_dir
    )
