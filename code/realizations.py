# Draw the centre triangulation and three sampled labelled triangulations.
from pathlib import Path
import json
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import latex_style
from matplotlib.collections import LineCollection, PatchCollection
from matplotlib.patches import Circle
from matplotlib.lines import Line2D

INK = "#151515"
BLUE = "#2875B7"
ORANGE = "#DB7627"
MUTED = "#90A4A9"


def _edge_set(edges, n):
    result = set()
    for edge in edges:
        if len(edge) != 2:
            raise ValueError("every edge needs two endpoints")
        a, b = map(int, edge)
        if a == b or min(a, b) < 0 or max(a, b) >= n:
            raise ValueError("invalid labelled edge")
        result.add(tuple(sorted((a, b))))
    return result


def _line_edges(ax, points, edges, colour, width, order):
    if edges:
        segments = points[np.asarray(sorted(edges), dtype=int)]
        ax.add_collection(
            LineCollection(segments, colors=colour, linewidths=width, zorder=order)
        )


def render_realizations(data, output_dir):
    centres = np.asarray(data["centres"], dtype=float)
    sigma = float(data.get("sigma", 0.035))
    if centres.ndim != 2 or centres.shape[1] != 2 or (not np.isfinite(centres).all()):
        raise ValueError("finite N x 2 centres are required")
    n = len(centres)
    reference = _edge_set(data["centre_edges"], n)
    samples = data["samples"]
    if len(samples) < 3:
        raise ValueError("three complete sample configurations are required")
    samples = samples[:3]
    sample_points, sample_edges = ([], [])
    for sample in samples:
        points = np.asarray(sample["points"], dtype=float)
        if points.shape != centres.shape or not np.isfinite(points).all():
            raise ValueError("every sample must retain the full labelled site set")
        sample_points.append(points)
        sample_edges.append(_edge_set(sample["edges"], n))
    all_points = np.concatenate([centres] + sample_points)
    lower = np.minimum(all_points.min(axis=0), centres.min(axis=0) - 2 * sigma)
    upper = np.maximum(all_points.max(axis=0), centres.max(axis=0) + 2 * sigma)
    midpoint = (lower + upper) / 2
    radius = max(upper - lower) / 2 + 0.035
    xmin, ymin = midpoint - radius
    xmax, ymax = midpoint + radius
    metadata = {
        "site_count": n,
        "sigma": sigma,
        "reference_edges": len(reference),
        "samples": [],
        "disk_radius": "2 sigma",
        "disk_probability": float(1 - np.exp(-2)),
        "edge_comparison": "unordered pairs of fixed site labels",
        "geometry_source": "supplied centre_edges and sample edges",
        "centre_reference_zorder": 0.5,
        "centre_marker_zorder": 1.5,
        "sample_edges_zorder": [2, 3],
        "centre_reference_position": "original centre coordinates, identical to (a)",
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
            "axes.labelcolor": INK,
            "xtick.color": INK,
            "ytick.color": INK,
        }
    ):
        fig, axes = plt.subplots(2, 2, figsize=(6.25, 5.75))
        fig.subplots_adjust(
            left=0.085, right=0.985, bottom=0.145, top=0.945, wspace=0.19, hspace=0.24
        )
        for ax in axes.flat:
            ax.set_aspect("equal")
            ax.set_xlim(xmin, xmax)
            ax.set_ylim(ymin, ymax)
            ticks = [v for v in (-0.5, 0, 0.5, 1) if xmin < v < xmax]
            yticks = [v for v in (-0.5, 0, 0.5, 1) if ymin < v < ymax]
            ax.set_xticks(ticks)
            ax.set_yticks(yticks)
            ax.tick_params(labelsize=8, width=0.45, length=2, pad=2)
            for spine in ax.spines.values():
                spine.set_color("#CFD9DC")
                spine.set_linewidth(0.5)
        ax = axes[0, 0]
        disks = PatchCollection(
            [Circle(c, 2 * sigma) for c in centres],
            facecolors="#2875B7",
            edgecolors="#2375A6",
            linewidths=0.35,
            alpha=0.26,
            zorder=0,
        )
        ax.add_collection(disks)
        _line_edges(ax, centres, reference, INK, 0.58, 2)
        ax.scatter(
            centres[:, 0],
            centres[:, 1],
            s=10,
            facecolor="white",
            edgecolor=INK,
            linewidth=0.65,
            zorder=4,
        )
        ax.set_title(
            "(a) Centres and $2\\sigma$ disks", loc="left", pad=6, fontsize=9.5
        )
        for k, (ax, points, edges) in enumerate(
            zip(list(axes.flat)[1:], sample_points, sample_edges)
        ):
            common, added, removed = (
                edges & reference,
                edges - reference,
                reference - edges,
            )
            ax.add_collection(
                LineCollection(
                    centres[np.asarray(sorted(reference))],
                    colors="#A5A5A5",
                    linewidths=0.42,
                    linestyles=(0, (3.0, 2.6)),
                    zorder=0.5,
                )
            )
            displacements = np.stack((centres, points), axis=1)
            ax.add_collection(
                LineCollection(
                    displacements, colors="#AFBEC2", linewidths=0.43, zorder=1
                )
            )
            _line_edges(ax, points, common, INK, 0.57, 2)
            _line_edges(ax, points, added, ORANGE, 0.95, 3)
            ax.scatter(
                centres[:, 0],
                centres[:, 1],
                s=8,
                facecolor="white",
                edgecolor=MUTED,
                linewidth=0.5,
                zorder=1.5,
            )
            ax.scatter(
                points[:, 0],
                points[:, 1],
                s=9,
                facecolor=INK,
                edgecolor="white",
                linewidth=0.25,
                zorder=5,
            )
            ax.set_title(
                f"({chr(ord('b') + k)}) Realization {k + 1}: {len(added)} added edges",
                loc="left",
                pad=6,
                fontsize=9.5,
            )
            metadata["samples"].append(
                {
                    "draw": k + 1,
                    "edges": len(edges),
                    "shared_edges": len(common),
                    "added_edges": len(added),
                    "removed_edges": len(removed),
                    "edge_set_changed": edges != reference,
                }
            )
        for ax in axes[1, :]:
            ax.set_xlabel("$x$", labelpad=2, fontsize=9)
        for ax in axes[:, 0]:
            ax.set_ylabel("$y$", labelpad=6, fontsize=9, rotation=0, va="center")
        handles = [
            Line2D(
                [0],
                [0],
                color="#A5A5A5",
                lw=0.6,
                linestyle=(0, (3.0, 2.6)),
                label="Centre triangulation",
            ),
            Line2D([0], [0], color=INK, lw=0.7, label="Shared labelled edge"),
            Line2D([0], [0], color=ORANGE, lw=1.1, label="Added labelled edge"),
            Line2D(
                [0],
                [0],
                marker="o",
                ms=3.5,
                mec=MUTED,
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
                mfc=INK,
                mew=0.25,
                lw=0,
                label="Sampled point",
            ),
        ]
        fig.legend(
            handles=handles,
            loc="lower center",
            bbox_to_anchor=(0.52, 0.015),
            ncol=3,
            fontsize=8.0,
            frameon=False,
            handlelength=1.9,
            columnspacing=2.1,
            labelspacing=0.65,
        )
        output_dir = Path(output_dir)
        output_dir.mkdir(parents=True, exist_ok=True)
        fig.savefig(output_dir / "gaussian_realizations.pdf", dpi=400)
        fig.savefig(output_dir / "gaussian_realizations.png", dpi=300)
        plt.close(fig)
    (output_dir / "gaussian_realizations_metadata.json").write_text(
        json.dumps(metadata, indent=2) + "\n", encoding="utf-8"
    )
    return metadata


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("input_json")
    parser.add_argument("output_dir")
    args = parser.parse_args()
    render_realizations(
        json.loads(Path(args.input_json).read_text(encoding="utf-8")), args.output_dir
    )
