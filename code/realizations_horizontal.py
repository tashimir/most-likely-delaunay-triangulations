# Compare the centre triangulation with two stored sampled triangulations in one row.
from pathlib import Path
import argparse
import hashlib
import json
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection, PatchCollection
from matplotlib.lines import Line2D
from matplotlib.patches import Circle
import latex_style


def edge_set(edges):
    return {tuple(sorted(edge)) for edge in edges}


def lines(ax, points, edges, color, width, order):
    ax.add_collection(
        LineCollection(
            points[np.asarray(sorted(edges))],
            colors=color,
            linewidths=width,
            zorder=order,
        )
    )


def render(source, output, reference_width=0.52):
    source, output = (Path(source), Path(output))
    data = json.loads(source.read_text(encoding="utf-8"))
    centres = np.asarray(data["centres"], dtype=float)
    sigma = float(data["sigma"])
    reference = edge_set(data["centre_edges"])
    samples = data["samples"][:2]
    all_points = np.concatenate(
        [centres] + [np.asarray(s["points"]) for s in data["samples"][:3]]
    )
    lower = np.minimum(all_points.min(axis=0), centres.min(axis=0) - 2 * sigma)
    upper = np.maximum(all_points.max(axis=0), centres.max(axis=0) + 2 * sigma)
    midpoint = (lower + upper) / 2
    radius = max(upper - lower) / 2 + 0.035
    minimum, maximum = (midpoint - radius, midpoint + radius)
    ink, orange, grey, light_blue = ("#151515", "#DB7627", "#8C8C8C", "#AABFC8")
    fig, axes = plt.subplots(1, 3, figsize=(6.25, 2.78))
    fig.subplots_adjust(left=0.065, right=0.99, bottom=0.28, top=0.87, wspace=0.16)
    for k, ax in enumerate(axes):
        ax.set_aspect("equal")
        ax.set_xlim(minimum[0], maximum[0])
        ax.set_ylim(minimum[1], maximum[1])
        ax.set_xticks([-0.5, 0, 0.5])
        ax.set_yticks([-0.5, 0, 0.5] if k == 0 else [])
        ax.tick_params(labelsize=9.5, width=0.5, length=2, pad=2)
        ax.set_xlabel("$x$", labelpad=1, fontsize=10.3)
        for spine in ax.spines.values():
            spine.set_color("#CFD9DC")
            spine.set_linewidth(0.5)
    axes[0].set_ylabel("$y$", labelpad=4, fontsize=10.3, rotation=0, va="center")
    axes[0].add_collection(
        PatchCollection(
            [Circle(c, 2 * sigma) for c in centres],
            facecolors="#2875B7",
            edgecolors="#2375A6",
            linewidths=0.35,
            alpha=0.26,
            zorder=0,
        )
    )
    lines(axes[0], centres, reference, ink, 0.57, 2)
    axes[0].scatter(
        centres[:, 0],
        centres[:, 1],
        s=8.5,
        facecolor="white",
        edgecolor=ink,
        linewidth=0.6,
        zorder=4,
    )
    axes[0].set_title("(a) Centres", loc="left", pad=7, fontsize=10.4)
    comparisons = []
    for k, (ax, sample) in enumerate(zip(axes[1:], samples), start=1):
        points = np.asarray(sample["points"])
        edges = edge_set(sample["edges"])
        common, added, removed = (
            edges & reference,
            edges - reference,
            reference - edges,
        )
        ax.add_collection(
            LineCollection(
                centres[np.asarray(sorted(reference))],
                colors=grey,
                linewidths=reference_width,
                linestyles=(0, (2.8, 2.4)),
                zorder=0.5,
            )
        )
        ax.add_collection(
            LineCollection(
                np.stack((centres, points), axis=1),
                colors=light_blue,
                linewidths=0.35,
                zorder=1,
            )
        )
        lines(ax, points, common, ink, 0.62, 2)
        lines(ax, points, added, orange, 1.0, 3)
        ax.scatter(
            centres[:, 0],
            centres[:, 1],
            s=7,
            facecolor="white",
            edgecolor="#849BA4",
            linewidth=0.5,
            zorder=1.5,
        )
        ax.scatter(
            points[:, 0],
            points[:, 1],
            s=8,
            facecolor=ink,
            edgecolor="white",
            linewidth=0.2,
            zorder=5,
        )
        ax.set_title(
            f"({chr(97 + k)}) {len(added)} added edges",
            loc="left",
            pad=7,
            fontsize=10.4,
        )
        comparisons.append(
            {
                "sample_index": k,
                "edges": len(edges),
                "shared_edges": len(common),
                "added_edges": len(added),
                "removed_edges": len(removed),
            }
        )
    handles = [
        Line2D(
            [0],
            [0],
            color=grey,
            lw=reference_width,
            linestyle=(0, (2.8, 2.4)),
            label="Centre triangulation",
        ),
        Line2D([0], [0], color=ink, lw=0.7, label="Shared labelled edge"),
        Line2D([0], [0], color=orange, lw=1.1, label="Added labelled edge"),
        Line2D(
            [0],
            [0],
            marker="o",
            ms=3.5,
            mec="#849BA4",
            mfc="white",
            mew=0.6,
            lw=0,
            label="Centre",
        ),
        Line2D(
            [0],
            [0],
            marker="o",
            ms=3.5,
            mec="white",
            mfc=ink,
            mew=0.2,
            lw=0,
            label="Sampled point",
        ),
    ]
    fig.legend(
        handles=handles,
        loc="lower center",
        bbox_to_anchor=(0.515, 0.003),
        ncol=3,
        fontsize=9.4,
        frameon=False,
        handlelength=1.7,
        columnspacing=1.2,
        labelspacing=0.55,
    )
    output.mkdir(parents=True, exist_ok=True)
    fig.savefig(output / "gaussian_realizations.pdf", dpi=400)
    fig.savefig(output / "gaussian_realizations.png", dpi=200)
    plt.close(fig)
    result = {
        "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "site_count": len(centres),
        "sigma": sigma,
        "axis_limits": [minimum.tolist(), maximum.tolist()],
        "samples": comparisons,
        "parts": 3,
        "centre_reference_line_width_points": reference_width,
        "centre_reference_colour": grey,
        "centre_reference_zorder": 0.5,
        "sample_edge_zorders": [2, 3],
        "figure_size_inches": [6.25, 2.78],
        "font": "Latin Modern through pdfLaTeX",
    }
    (output / "gaussian_realizations_metadata.json").write_text(
        json.dumps(result, indent=2) + "\n"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("source")
    parser.add_argument("output")
    parser.add_argument("--reference-width", type=float, default=0.52)
    args = parser.parse_args()
    render(args.source, args.output, args.reference_width)
