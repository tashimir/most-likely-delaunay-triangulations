# In "From local responses to a score on the graph", draw bounded responses, local geometric control, and the probability loss under repetition.
from pathlib import Path
import math
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch, Circle, Rectangle, FancyArrowPatch
import latex_style

BLUE = "#2875B7"
ORANGE = "#DB7627"


def axes_style(ax):
    ax.spines[["top", "right"]].set_visible(False)
    ax.tick_params(labelsize=8.5, width=0.6, length=3)
    for edge in ["left", "bottom"]:
        ax.spines[edge].set_linewidth(0.6)


def save(fig, out, name):
    fig.savefig(out / (name + ".pdf"), facecolor="white")
    plt.close(fig)


def bounded_responses(out):
    fig = plt.figure(figsize=(6.6, 2.85))
    ax = fig.add_axes([0.075, 0.22, 0.43, 0.66])
    y = np.linspace(0, 23, 921)
    t, tp = 0.2, 0.05
    f, g = np.minimum(t * y, 1), np.minimum(tp * y, 1)
    ax.fill_between(y, f * g, g, where=y <= 1 / t, color="#FBE9D8", zorder=0)
    ax.plot(y, f, color=BLUE, lw=1.7)
    ax.plot(y, f * g, color="black", lw=1.65, zorder=3)
    ax.plot(y, g, color=ORANGE, lw=1.55, ls=(0, (4.2, 2.4)), zorder=4)
    for x in [1 / t, 1 / tp]:
        ax.plot([x, x], [0, 1], color=".57", lw=0.65, ls=(0, (1, 2)), zorder=0.5)
    ax.plot(1 / t, 1, "o", ms=3.5, mfc="white", mec=BLUE, mew=0.8, zorder=5)
    ax.plot(1 / tp, 1, "s", ms=3.5, mfc="white", mec=ORANGE, mew=0.8, zorder=5)
    ax.text(10.5, 1.055, r"$\min\{tY,1\}$", fontsize=9, ha="center")
    ax.annotate(
        r"$\min\{t^{\prime}Y,1\}$",
        xy=(14, 0.7),
        xytext=(15.0, 0.43),
        fontsize=9,
        ha="center",
        arrowprops={"arrowstyle": "-", "color": "black", "lw": 0.6},
    )
    ax.annotate(
        "Product",
        xy=(2.6, 0.0676),
        xytext=(9.2, 0.17),
        fontsize=9,
        arrowprops={"arrowstyle": "-", "color": "black", "lw": 0.6},
    )
    ax.set(xlim=(0, 23), ylim=(0, 1.18), xticks=[0, 5, 20], yticks=[0, 0.5, 1])
    ax.set_xticklabels(["$0$", r"$1/t$", r"$1/t^{\prime}$"])
    ax.set_yticklabels(["$0$", "$1/2$", "$1$"])
    ax.set_xlabel(r"Noise magnitude $Y=|U|$", fontsize=9, labelpad=5)
    axes_style(ax)
    fig.text(0.02, 0.965, "(a) Truncated linear comparators", fontsize=9.6, va="top")
    right = fig.add_axes([0.585, 0.13, 0.4, 0.73])
    right.set(xlim=(0, 1), ylim=(0, 1))
    right.axis("off")
    right.text(
        0,
        0.99,
        r"Cycle scale $\mathcal A(t)=\mathbb E\min(tY,1)$",
        fontsize=9,
        va="top",
    )
    right.plot([0.06, 0.88], [0.79, 0.79], color=".63", lw=0.65)
    right.plot(0.88, 0.79, "o", ms=6, mfc=BLUE, mec="black", mew=0.55, zorder=3)
    for x in [0.06, 0.88]:
        right.plot([x, x], [0.74, 0.84], color="black", lw=0.65)
    right.text(0.06, 0.70, "$0$", ha="center", va="top", fontsize=9)
    right.text(0.88, 0.70, r"$\mathcal A(t)$", ha="center", va="top", fontsize=10)
    right.text(0, 0.54, "Mean product at a bridge", fontsize=9, va="top")
    right.plot([0.06, 0.88], [0.33, 0.33], color=".72", lw=0.65)
    right.add_patch(
        Rectangle(
            (0.20, 0.27),
            0.34,
            0.12,
            facecolor="#FCE6D0",
            edgecolor="#AE5818",
            lw=1,
            hatch="/",
        )
    )
    right.text(
        0.37,
        0.33,
        r"$\widehat w$",
        ha="center",
        va="center",
        fontsize=11,
        bbox={"facecolor": "#FCE6D0", "edgecolor": "none", "pad": 1.6},
    )
    for x in [0.20, 0.54]:
        right.plot([x, x], [0.24, 0.42], color=ORANGE, lw=1.1)
    right.text(
        0.20,
        0.17,
        r"$\mathcal A(t)\mathcal A(t^{\prime})$",
        ha="center",
        va="top",
        fontsize=9,
    )
    right.text(
        0.64, 0.17, r"$\mathcal A(t^{\prime})$", ha="center", va="top", fontsize=9
    )
    right.plot([0.54, 0.64], [0.24, 0.205], color="black", lw=0.5)
    right.text(
        0.48, -0.015, "Endpoint positions are schematic", ha="center", fontsize=8
    )
    fig.text(0.585, 0.965, "(b) Bounds for the mean product", fontsize=9.6, va="top")
    save(fig, out, "bounded_responses")
    return {
        "cycle_scale": t,
        "bridge_scale": tp,
        "saturation_points": [1 / t, 1 / tp],
        "bounds": "A(t) A(tprime) <= w_hat <= A(tprime) <= A(t)",
        "right_part": "schematic ordinal positions, not numerical expectations",
    }


def relative_coupling(out):
    fig = plt.figure(figsize=(6.6, 3.05))
    fig.text(0.016, 0.973, "(a) A single large displacement", fontsize=9.6, va="top")
    fig.text(
        0.515, 0.973, "(b) First crossings on a dyadic grid", fontsize=9.6, va="top"
    )
    ax = fig.add_axes([0.012, 0.47, 0.48, 0.40])
    ax.set_aspect("equal")
    ax.set(xlim=(-1.40, 11.35), ylim=(-1.28, 1.80))
    ax.axis("off")
    centers = [(0, 0), (2, 0), (8, 0), (10, 0)]
    origin, target = (1, 0), (9.02, 0.25)
    assert all(x % 2 == 0 and y % 2 == 0 for x, y in centers)
    assert centers[2][0] - centers[1][0] - 2 >= 4
    assert all(math.dist(origin, center) == 1 for center in centers[:2])
    distances = [math.dist(target, center) for center in centers[2:]]
    assert (
        all(1 < distance < 1.1 for distance in distances)
        and distances[0] != distances[1]
    )
    zoom = fig.add_axes([0.045, 0.116, 0.178, 0.216])
    zoom.set_aspect("equal")
    zoom.set(xlim=(8.78, 9.22), ylim=(-0.03, 0.50), xticks=[], yticks=[])
    for edge in zoom.spines.values():
        edge.set(color=".45", linewidth=0.6)
    for canvas, visible_centers in [(ax, centers), (zoom, centers[2:])]:
        for center in visible_centers:
            canvas.add_patch(
                Circle(
                    center,
                    1.1,
                    facecolor="#F7D9B7",
                    edgecolor="#975018",
                    ls=(0, (3, 1.8)),
                    lw=0.82,
                )
            )
        for center in visible_centers:
            canvas.add_patch(
                Circle(center, 1, facecolor="#F4F8FB", edgecolor=BLUE, lw=0.92)
            )
        overlap = Circle(
            centers[2], 1.1, facecolor="#E0A76F", edgecolor="none", alpha=0.68
        )
        canvas.add_patch(overlap)
        overlap.set_clip_path(Circle(centers[3], 1.1, transform=canvas.transData))
        for center in centers[2:]:
            canvas.add_patch(
                Circle(
                    center,
                    1.1,
                    facecolor="none",
                    edgecolor="#975018",
                    ls=(0, (3, 1.8)),
                    lw=0.75,
                )
            )
        canvas.plot(*target, "o", mfc="#9F431A", mec="black", mew=0.5, ms=4.3, zorder=6)
    ax.plot(*origin, "o", mfc="white", mec="black", mew=0.8, ms=4.1, zorder=5)
    ax.add_patch(
        FancyArrowPatch(
            (1.08, 0.14),
            (8.94, 0.37),
            connectionstyle="arc3,rad=-.27",
            arrowstyle="-|>",
            mutation_scale=8,
            lw=0.8,
            color="black",
            zorder=5,
        )
    )
    ax.text(1, 1.42, "Source", fontsize=8.9, ha="center")
    ax.text(9, 1.42, "Reached block", fontsize=8.9, ha="center")
    ax.add_patch(
        Rectangle(
            (8.78, -0.03),
            0.44,
            0.53,
            facecolor="none",
            edgecolor=".18",
            ls=(0, (2, 1.5)),
            lw=0.65,
            zorder=7,
        )
    )
    fig.text(0.237, 0.287, r"Reach: radius $11/10$", fontsize=8.8)
    fig.text(0.237, 0.196, r"Decision circle: radius $1$", fontsize=8.8)
    fig.text(
        0.257,
        0.039,
        r"At most $4$ cells in at most $2$ blocks",
        fontsize=9,
        ha="center",
    )

    disk_mean = 4 / (3 * math.pi)
    offsets = np.array([-1, 0, 1])
    ratios = disk_mean * 2.0 ** (1 - offsets)
    theta = np.linspace(0, math.pi / 2, 2049)
    projected_mean = np.trapezoid(
        4 * np.sin(theta) * np.cos(theta) ** 2 / math.pi, theta
    )
    assert math.isclose(disk_mean, projected_mean, rel_tol=1e-6)
    assert ratios[0] > 1 and 0.5 < ratios[1] <= 1 and ratios[2] < 0.5
    for level, gap in [(12, 9), (31, 37)]:
        thresholds = [2.0 ** (-level), 2.0 ** (-level - gap - 1)]
        crossings = [
            next(k for k in range(3, level + gap + 2) if disk_mean * 2.0 ** (-k) <= h)
            for h in thresholds
        ]
        assert crossings == [level - 1, level + gap]
        for crossing, threshold in zip(crossings, thresholds):
            measured = disk_mean * 2.0 ** (-crossing - offsets) / threshold
            assert np.allclose(measured, ratios, rtol=1e-14, atol=0)
    for group, (left, symbol, color, threshold) in enumerate(
        [(0.615, "j", BLUE, r"a"), (0.825, r"j^{\prime}", "#A25A24", r"c_1a/2")]
    ):
        ax = fig.add_axes([left, 0.286, 0.137, 0.355])
        ax.axhspan(0.5, 1, color=color, alpha=0.10, lw=0)
        ax.axhline(1, color=".34", ls=(0, (3, 2)), lw=0.7)
        ax.plot(offsets, ratios, color=color, lw=1.25, zorder=2)
        ax.scatter(
            offsets,
            ratios,
            color="white",
            edgecolors=color,
            s=17,
            linewidths=0.85,
            zorder=3,
        )
        ax.scatter(
            [0],
            [ratios[1]],
            color=color,
            marker="o" if group == 0 else "s",
            edgecolors="black",
            s=26,
            linewidths=0.5,
            zorder=4,
        )
        ax.set(xlim=(-1.25, 1.25), ylim=(0.28, 1.90), xticks=[0], yticks=[0.5, 1, 1.5])
        ax.set_xticklabels(["$" + symbol + "$"])
        ax.set_yticklabels(["$1/2$", "$1$", "$3/2$"] if group == 0 else [])
        axes_style(ax)
        ax.spines["left"].set_visible(group == 0)
        if group:
            ax.tick_params(axis="y", left=False)
        ax.text(
            0.5,
            1.08,
            "$h=" + threshold + "$",
            transform=ax.transAxes,
            ha="center",
            fontsize=8.9,
        )
    fig.text(
        0.755,
        0.815,
        r"Uniform unit disk: $\mathcal A(t)=4t/(3\pi)$",
        fontsize=8.7,
        ha="center",
    )
    fig.text(
        0.528, 0.47, r"$\mathcal A(2^{-k})/h$", fontsize=8.7, rotation=90, va="center"
    )
    fig.text(0.787, 0.258, r"$\cdots$", fontsize=9.3, ha="center")
    fig.text(
        0.79, 0.135, r"Grid index $k$ around each crossing", fontsize=8.6, ha="center"
    )
    fig.text(
        0.78, 0.039, r"$j^{\prime}-j=d+1$ for $c_1=2^{-d}$", fontsize=9, ha="center"
    )
    save(fig, out, "relative_coupling")
    return {
        "source_cells": 2,
        "reached_cells_upper_bound": 2,
        "blocks_upper_bound": 2,
        "decision_radius": 1,
        "influence_radius": 1.1,
        "source_point": list(origin),
        "target_point": list(target),
        "centers": centers,
        "target_distances_to_reached_centers": [
            math.dist(c, target) for c in centers[2:]
        ],
        "law": "uniform unit disk; E|U|=4/(3*pi); A(t)=4*t/(3*pi) for 0<=t<=1",
        "thresholds": ["a", "c1*a/2"],
        "exponent_choice": "a=2^(-L) with L sufficiently large; c1=2^(-d) admissibly small in the block lemma",
        "first_crossings": ["j=L-1", "jprime=L+d"],
        "grid_offsets": offsets.tolist(),
        "normalized_values_at_both_crossings": ratios.tolist(),
    }


def amplification(out):
    fig = plt.figure(figsize=(6.65, 3.05))
    left = fig.add_axes([0.008, 0.135, 0.46, 0.76])
    left.set(xlim=(0, 1), ylim=(0, 1))
    left.axis("off")
    left.add_patch(
        FancyBboxPatch(
            (0.16, 0.065),
            0.81,
            0.72,
            boxstyle="round,pad=.012,rounding_size=.018",
            edgecolor="#496272",
            facecolor="white",
            lw=0.85,
        )
    )
    left.add_patch(
        Rectangle(
            (0.485, 0.085), 0.16, 0.68, facecolor="#FAE2BF", edgecolor="#AF6023", lw=0.9
        )
    )
    for x, label in [(0.29, "$1$"), (0.565, "$b_*$"), (0.84, "$B$")]:
        left.text(x, 0.84, label, fontsize=9.5, ha="center")
    for y, label in [(0.655, "$1$"), (0.485, "$2$"), (0.185, "$r$")]:
        left.text(0.083, y, label, fontsize=9, ha="center", va="center")
        left.plot([0.23, 0.9], [y, y], color="#B5C3CB", lw=0.6, zorder=1)
        left.plot(
            [0.29, 0.84],
            [y, y],
            "o",
            mec="#36576B",
            mfc="white",
            ms=5.6,
            lw=0,
            zorder=3,
        )
        left.plot(0.565, y, "s", mec="#804314", mfc="#D47D31", ms=5.7, zorder=3)
        for x in [0.423, 0.704]:
            left.text(
                x,
                y,
                r"$\cdots$",
                ha="center",
                va="center",
                fontsize=8.5,
                bbox={"fc": "white", "ec": "none", "pad": 0.1},
            )
    for x in [0.083, 0.29, 0.565, 0.84]:
        left.text(x, 0.337, r"$\vdots$", fontsize=10, ha="center", va="center")
    left.text(0.082, 0.84, "Copy", fontsize=9, ha="center")
    left.text(0.555, 0.985, "Candidate index", fontsize=9, ha="center", va="top")
    fig.text(0.016, 0.987, "(a) Repeat all candidates", fontsize=10, va="top")
    fig.text(0.254, 0.10, "One joint completion", fontsize=9, ha="center")
    ax = fig.add_axes([0.615, 0.235, 0.365, 0.61])
    repetitions = np.arange(66)
    bound = math.e * 0.9**repetitions + 0.5 / 8
    ax.axhspan(0.0625, 0.125, color="#ECEFE9", zorder=0)
    ax.axhline(0.125, color="#354E3F", lw=0.9, ls=(0, (5, 2.5)))
    ax.axhline(0.0625, color="#4A565D", lw=0.8, ls=(0, (1, 2)))
    ax.plot(repetitions, bound, color="#206899", lw=1.55)
    ax.plot(
        50, bound[50], "o", ms=5.7, mfc="#BFE4F0", mec="#173E57", mew=0.65, zorder=4
    )
    ax.annotate(
        r"$0.0765$",
        xy=(50, bound[50]),
        xytext=(53, 0.235),
        fontsize=9,
        ha="center",
        arrowprops={"arrowstyle": "-", "color": "#47555D", "lw": 0.7, "shrinkB": 4},
    )
    ax.text(17, 1.48, r"$e(1-\beta)^r+c/8$", fontsize=9.4)
    ax.set(
        xlim=(0, 65),
        ylim=(0.046, 3.2),
        yscale="log",
        xticks=[0, 25, 50],
        yticks=[0.0625, 0.125, 0.5, 2],
    )
    ax.set_yticklabels([r"$c/8$", r"$c/4$", r"$1/2$", "$2$"])
    ax.tick_params(axis="y", which="minor", left=False)
    ax.set_xlabel(r"Independent repetitions $r$", fontsize=9, labelpad=3)
    ax.set_ylabel(r"Probability bound / $P_*$", fontsize=9, labelpad=2)
    axes_style(ax)
    fig.text(0.595, 0.987, "(b) Bound for each failed type", fontsize=10, va="top")
    fig.text(
        0.80,
        0.063,
        r"Illustration: $\beta=0.1$, $c=1/2$, $h=5$",
        fontsize=9,
        ha="center",
    )
    save(fig, out, "amplification")
    return {
        "h": 5,
        "beta": 0.1,
        "c": 0.5,
        "r": 50,
        "bound": float(bound[50]),
        "target": 0.125,
        "first_integer_below_target": int(np.flatnonzero(bound < 0.125)[0]),
        "curve": "exp(1)*(1-beta)^r+c/8",
        "ordinate": "upper bound divided by P_*, logarithmic axis",
        "highlight": "one suitable candidate, unknown to the reduction, repeated with the complete list",
    }
