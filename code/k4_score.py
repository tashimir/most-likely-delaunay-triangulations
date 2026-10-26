# Enumerate vertex subsets of K4 and draw the independent-set objective.
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations
import json
import hashlib
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import latex_style
from matplotlib.lines import Line2D

INK = "#223A44"
BLUE = "#2875B7"
ORANGE = "#DB7627"
MUTED = "#A3B1B5"
PALE = "#DCECEE"
POINTS = ((F(-1), F(-2, 3)), (F(1), F(-2, 3)), (F(0), F(7, 6)), (F(0), F(0)))
EDGES = tuple(combinations(range(4), 2))
A_PRODUCT = F(1, 8)
FIELD = F(1) + F(3, 2) * A_PRODUCT
ALPHA = F(3, 2) - FIELD / 2


def _fraction(value):
    value = F(value)
    return (
        str(value.numerator)
        if value.denominator == 1
        else str(value.numerator) + "/" + str(value.denominator)
    )


def _tex_fraction(value):
    value = F(value)
    sign = "-" if value < 0 else ""
    value = abs(value)
    if value.denominator == 1:
        return sign + str(value.numerator)
    return sign + "\\frac{" + str(value.numerator) + "}{" + str(value.denominator) + "}"


def _orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def _crosses(e1, e2):
    if set(e1) & set(e2):
        return False
    a, b = (POINTS[i] for i in e1)
    c, d = (POINTS[i] for i in e2)
    return (
        _orient(a, b, c) * _orient(a, b, d) < 0
        and _orient(c, d, a) * _orient(c, d, b) < 0
    )


def _certificate():
    lower, upper = (1 + A_PRODUCT, 1 + 2 * A_PRODUCT)
    if not F(0) < A_PRODUCT <= F(1, 4):
        raise ValueError("A finite geometric or numerical check failed.")
    if not lower < FIELD < upper:
        raise ValueError("A finite geometric or numerical check failed.")
    if not ALPHA == 1 - 3 * A_PRODUCT / 4:
        raise ValueError("A finite geometric or numerical check failed.")
    if not 1 - A_PRODUCT <= ALPHA <= 1 - A_PRODUCT / 2:
        raise ValueError("A finite geometric or numerical check failed.")
    if not F(3, 4) <= ALPHA < F(1):
        raise ValueError("A finite geometric or numerical check failed.")
    if not all((not _crosses(e, f) for e, f in combinations(EDGES, 2))):
        raise ValueError("A finite geometric or numerical check failed.")
    if not all(
        (_orient(POINTS[i], POINTS[(i + 1) % 3], POINTS[3]) > 0 for i in range(3))
    ):
        raise ValueError("A finite geometric or numerical check failed.")
    records = []
    for mask in range(16):
        chosen = {i for i in range(4) if mask & 1 << i}
        z = [1 if i in chosen else -1 for i in range(4)]
        conflicts = sum((a in chosen and b in chosen for a, b in EDGES))
        score = ALPHA * len(chosen) - conflicts
        full_quadratic = -sum((z[a] * z[b] for a, b in EDGES)) - FIELD * sum(z)
        empty_quadratic = F(-6) + 4 * FIELD
        if not (full_quadratic - empty_quadratic) / 4 == score:
            raise ValueError("A finite geometric or numerical check failed.")
        if not conflicts == len(chosen) * (len(chosen) - 1) // 2:
            raise ValueError("A finite geometric or numerical check failed.")
        records.append(
            {
                "selected_labels": [i + 1 for i in sorted(chosen)],
                "positive_phases": len(chosen),
                "selected_edges": conflicts,
                "score": _fraction(score),
                "full_score_minus_empty_over_4w": _fraction(
                    (full_quadratic - empty_quadratic) / 4
                ),
            }
        )
    optimum = max((F(item["score"]) for item in records))
    maximizers = [
        item["selected_labels"] for item in records if F(item["score"]) == optimum
    ]
    if not maximizers == [[1], [2], [3], [4]]:
        raise ValueError("A finite geometric or numerical check failed.")
    return {
        "figure": "k4_score",
        "evidence_kind": "exact algebraic expository example",
        "source": "Independent-set scores on K4: (29/32)|S| - |E(S)|",
        "objective": "Psi(S) = alpha |S| - |E(S)|, alpha = 3/2 - J lambda / w",
        "normalization": "The quadratic score relative to the empty set is divided by 4w > 0; every maximizer is preserved.",
        "symbolic_choice": {
            "a": "epsilon_nu * varrho in (0, 1/4]",
            "b": "1 + 3 a / 2",
            "field_interval": "[1+a, 1+2a]",
            "alpha": "1 - 3 a / 4",
            "score_by_k": ["0", "1-3a/4", "1-3a/2", "-9a/4", "-2-3a"],
            "singleton_margin_over_k2": "3a/4",
            "interpretation": "Valid midpoint specialization for any allowed a. It does not assert that a fixed noise law has been calibrated to the displayed a.",
        },
        "displayed_specialization": {
            "a": _fraction(A_PRODUCT),
            "b": _fraction(FIELD),
            "field_interval": [_fraction(lower), _fraction(upper)],
            "alpha": _fraction(ALPHA),
            "score_by_k": [_fraction(ALPHA * k - F(k * (k - 1), 2)) for k in range(5)],
            "margin_over_best_incorrect_size": _fraction(3 * A_PRODUCT / 4),
        },
        "geometry": {
            "vertices": [[_fraction(x), _fraction(y)] for x, y in POINTS],
            "edges": [[a + 1, b + 1] for a, b in EDGES],
            "strict_interior_vertex": 4,
            "proper_edge_crossings": 0,
            "verified_with": "fractions.Fraction orientation predicates",
        },
        "all_16_subsets": records,
        "maximizers": maximizers,
        "probability_status": "Scores are quadratic comparison values, not exact probabilities. Exact singleton probabilities may differ.",
    }


def render_k4(output_dir):
    output_dir = Path(output_dir)
    output_dir.mkdir(parents=True, exist_ok=True)
    certificate = _certificate()
    score = [ALPHA * k - F(k * (k - 1), 2) for k in range(5)]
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
        fig = plt.figure(figsize=(6.25, 3.85))
        left, right = (0.105, 0.975)
        graph_width = (right - left) / 5
        for k in range(5):
            ax = fig.add_axes([left + k * graph_width, 0.598, graph_width, 0.3])
            selected = set(range(k))
            for a, b in EDGES:
                conflict = a in selected and b in selected
                ax.plot(
                    [float(POINTS[a][0]), float(POINTS[b][0])],
                    [float(POINTS[a][1]), float(POINTS[b][1])],
                    color=ORANGE if conflict else MUTED,
                    linewidth=1.25 if conflict else 0.65,
                    zorder=1,
                    solid_capstyle="round",
                )
            label_offsets = ((-0.24, -0.16), (0.24, -0.16), (0, 0.29), (0.25, 0.14))
            for i, (x, y) in enumerate(POINTS):
                ax.scatter(
                    float(x),
                    float(y),
                    s=25,
                    zorder=3,
                    facecolor=BLUE if i in selected else "white",
                    edgecolor=BLUE if i in selected else INK,
                    linewidth=0.85,
                )
                dx, dy = label_offsets[i]
                ax.text(
                    float(x) + dx,
                    float(y) + dy,
                    "$" + str(i + 1) + "$",
                    ha="center",
                    va="center",
                    fontsize=8,
                )
            ax.set(xlim=(-1.45, 1.45), ylim=(-1.05, 1.65), aspect="equal")
            ax.set_axis_off()
            ax.text(
                0.5,
                -0.025,
                "$k=" + str(k) + "$",
                transform=ax.transAxes,
                ha="center",
                va="top",
                fontsize=9,
            )
        fig.text(0.012, 0.905, "(a)", fontsize=9.5, ha="left", va="baseline")
        ax = fig.add_axes([left, 0.135, right - left, 0.385])
        ax.axhline(0, color=MUTED, linewidth=0.65, zorder=1)
        for k, value in enumerate(score):
            color = BLUE if k == 1 else ORANGE if k >= 2 else INK
            ax.plot(
                [k, k],
                [0, float(value)],
                color=color,
                linewidth=1.6 if k == 1 else 1.05,
                zorder=2,
            )
            ax.scatter(k, float(value), s=29 if k == 1 else 21, color=color, zorder=3)
            if k == 0:
                xytext, ha, va = ((0, -6), "center", "top")
            else:
                xytext, ha, va = ((6.5, 0), "left", "center")
            ax.annotate(
                "$" + _fraction(value) + "$",
                (k, float(value)),
                xytext=xytext,
                textcoords="offset points",
                ha=ha,
                va=va,
                fontsize=9,
                color=INK,
            )
        ax.annotate(
            "four singleton maximizers",
            (1, float(score[1])),
            xytext=(-7, 0),
            textcoords="offset points",
            ha="right",
            va="center",
            fontsize=8,
            color=INK,
        )
        ax.text(
            4.45,
            1.22,
            "$\\Psi(S)=\\tfrac{29}{32}\\,k-\\tbinom{k}{2}$",
            ha="right",
            va="center",
            fontsize=9,
        )
        ax.set_xlim(-0.5, 4.5)
        ax.set_ylim(-3.0, 1.6)
        ax.set_xticks(range(5))
        ax.set_yticks([-2, -1, 0, 1])
        ax.set_xlabel("Number of positive phases $k=|S|$", labelpad=4)
        ax.set_ylabel("$\\Psi(S)$", labelpad=6)
        ax.tick_params(labelsize=8, width=0.6, length=3)
        for side in ("top", "right"):
            ax.spines[side].set_visible(False)
        for side in ("bottom", "left"):
            ax.spines[side].set_color(MUTED)
            ax.spines[side].set_linewidth(0.6)
        fig.text(0.012, 0.535, "(b)", fontsize=9.5, ha="left", va="baseline")
        handles = [
            Line2D(
                [0],
                [0],
                marker="o",
                linestyle="none",
                markersize=4.5,
                markerfacecolor=BLUE,
                markeredgecolor=BLUE,
                label="selected vertex",
            ),
            Line2D(
                [0],
                [0],
                marker="o",
                linestyle="none",
                markersize=4.5,
                markerfacecolor="white",
                markeredgecolor=INK,
                label="unselected vertex",
            ),
            Line2D([0], [0], color=ORANGE, linewidth=1.3, label="selected edge"),
        ]
        fig.legend(
            handles=handles,
            loc="upper center",
            frameon=False,
            bbox_to_anchor=(0.54, 0.995),
            ncol=3,
            fontsize=8,
            handlelength=1.6,
            columnspacing=1.4,
        )
        stem = output_dir / "k4_score"
        fig.savefig(
            stem.with_suffix(".pdf"),
            metadata={
                "Title": "K4 phase selections and quadratic score",
                "Subject": "Exact illustrative algebraic specialization",
            },
        )
        fig.savefig(stem.with_suffix(".png"), dpi=240)
        plt.close(fig)
    certificate["files"] = {}
    for extension in (".pdf", ".png"):
        path = (output_dir / "k4_score").with_suffix(extension)
        certificate["files"][path.name] = {
            "bytes": path.stat().st_size,
            "sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        }
    (output_dir / "k4_score_certificate.json").write_text(
        json.dumps(certificate, indent=2, ensure_ascii=True) + "\n", encoding="utf-8"
    )
    return certificate


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("output_dir", type=Path)
    args = parser.parse_args()
    render_k4(args.output_dir)
