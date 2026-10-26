# Draw geometric completion, bounded responses and tail-encoding comparisons.
from pathlib import Path
import json
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import latex_style
from matplotlib.patches import Circle, Polygon
from matplotlib.collections import LineCollection
from math import erf


def ndtr(x):
    return np.vectorize(lambda y: 0.5 * (1 + erf(y / np.sqrt(2))))(x)


INK = "#223A44"
BLUE = "#2875B7"
ORANGE = "#DB7627"
LIGHT = "#DDECEF"
GRAY = "#8B999E"
STYLE = {
    "font.family": "serif",
    "font.serif": [],
    "font.size": 9,
    "mathtext.fontset": "cm",
    "pdf.fonttype": 42,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "axes.labelcolor": INK,
    "text.color": INK,
    "axes.edgecolor": "#819299",
    "xtick.color": INK,
    "ytick.color": INK,
}


def save(fig, out, name):
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    fig.savefig(out / (name + ".pdf"), dpi=400, facecolor="white")
    fig.savefig(out / (name + ".png"), dpi=250, facecolor="white")
    plt.close(fig)


def render_completion(data, out):
    with plt.rc_context(STYLE):
        fig, axs = plt.subplots(1, 3, figsize=(6.25, 2.55))
        base = np.array(data["base_points"])
        for k, ax in enumerate(axs):
            pts = base if k == 0 else np.array(data["variants"][k - 1]["points"])
            ax.set_aspect("equal")
            ax.axis("off")
            ax.set_xlim(-4.6, 4.9)
            ax.set_ylim(-3.2, 5.5)
            ax.add_patch(
                Circle(
                    (0, 0),
                    1,
                    facecolor=LIGHT,
                    edgecolor=BLUE,
                    lw=0.7,
                    ls=(0, (3, 2)),
                    alpha=0.75,
                )
            )
            if k == 0:
                ax.add_patch(
                    Polygon(base[[4, 5, 6]], fill=False, edgecolor=GRAY, lw=0.7)
                )
                ax.add_patch(
                    Polygon(
                        base[:4], closed=True, facecolor="white", edgecolor=INK, lw=0.8
                    )
                )
            else:
                v = data["variants"][k - 1]
                ax.add_collection(
                    LineCollection(
                        pts[np.array(v["edges"])], colors=GRAY, linewidths=0.6
                    )
                )
                for face in v["local_faces"]:
                    ax.add_patch(
                        Polygon(pts[face], facecolor=LIGHT, edgecolor="none", zorder=1)
                    )
                diag = pts[v["selected_diagonal"]]
                ax.plot(
                    diag[:, 0],
                    diag[:, 1],
                    color=BLUE if k == 1 else ORANGE,
                    lw=1.8,
                    zorder=3,
                )
                hull = pts[np.array(v["hull_edges"])]
                ax.add_collection(LineCollection(hull, colors=INK, linewidths=0.9))
            ax.scatter(pts[:4, 0], pts[:4, 1], s=10, c=INK, zorder=5)
            ax.scatter(
                pts[4:, 0],
                pts[4:, 1],
                s=15,
                c="white",
                edgecolors=INK,
                linewidths=0.7,
                zorder=5,
            )
            for i, (dx, dy) in enumerate(
                ((0.5, 0.05), (0.08, 0.5), (-0.55, 0), (0.05, -0.6))
            ):
                ax.text(
                    pts[i, 0] + dx,
                    pts[i, 1] + dy,
                    "$%s$" % "ABCD"[i],
                    fontsize=8.5,
                    ha="center",
                    va="center",
                )
            ax.set_title(
                ["(a) Base configuration", "(b) Diagonal $BD$", "(c) Diagonal $AC$"][k],
                fontsize=9,
                pad=10,
            )
        fig.subplots_adjust(left=0.015, right=0.99, top=0.84, bottom=0.11, wspace=0.1)
        fig.text(
            0.5,
            0.035,
            "Three outer guards fix the hull; one diagonal changes two of the nine bounded faces.",
            ha="center",
            fontsize=8,
        )
        save(fig, out, "completion")


def render_responses(out):
    with plt.rc_context(STYLE):
        fig, axs = plt.subplots(1, 2, figsize=(6.25, 2.8))
        z = np.linspace(0, 2.1, 500)
        axs[0].plot(z, np.minimum(z, 1), color=BLUE, lw=1.7, label="$\\min(z,1)$")
        axs[0].plot(
            z, np.minimum(z * z, 1), color=ORANGE, lw=1.5, label="$\\min(z^2,1)$"
        )
        axs[0].fill_between(z, np.minimum(z * z, 1), np.minimum(z, 1), color=LIGHT)
        axs[0].plot([0.5, 0.5], [0.25, 0.5], color=INK, lw=0.8)
        axs[0].plot([0.47, 0.53], [0.25, 0.25], color=INK, lw=0.8)
        axs[0].plot([0.47, 0.53], [0.5, 0.5], color=INK, lw=0.8)
        axs[0].annotate(
            "$z(1-z)$",
            xy=(0.5, 0.375),
            xytext=(1.08, 0.53),
            arrowprops={"arrowstyle": "-", "color": GRAY, "lw": 0.6},
            fontsize=10,
        )
        axs[0].set(
            xlim=(0, 2.1),
            ylim=(0, 1.08),
            xlabel="Scaled displacement $z=t|U|$",
            ylabel="Bounded response",
        )
        axs[0].set_title("(a) The unsaturated advantage", loc="left", fontsize=10)
        axs[0].legend(frameon=False, fontsize=8, loc="lower right")
        y = np.linspace(0, 7, 600)
        t = 0.2
        a = ndtr(y) - 0.5
        ell = ndtr(t * y / np.sqrt(2)) - 0.5
        axs[1].plot(y, a, color=BLUE, lw=1.7, label="$F(y)-1/2$")
        axs[1].plot(y, ell, color=ORANGE, lw=1.5, label="$L(ty)$")
        axs[1].fill_between(y, ell, a, color=LIGHT)
        axs[1].set(
            xlim=(0, 7),
            ylim=(0, 0.54),
            xlabel="Projection magnitude $y$",
            ylabel="Response",
        )
        axs[1].set_title("(b) Gaussian comparison, $t=0.2$", loc="left", fontsize=10)
        axs[1].legend(frameon=False, fontsize=8, loc="lower right")
        fig.subplots_adjust(left=0.09, right=0.985, bottom=0.21, top=0.85, wspace=0.4)
        save(fig, out, "bounded_responses")


def render_tail(out):
    with plt.rc_context(STYLE):
        fig, ax = plt.subplots(figsize=(6.25, 3.25))
        s = np.linspace(2, 16, 500)
        bgauss = np.log2(1 + np.sqrt(2 * s * np.log(2)))
        bcauchy = np.log2(1 + np.sqrt(np.exp2(2 * s) - 1))
        bq = np.log2(1 + np.exp(np.log(2) ** 2 * s * s))
        bout = np.logaddexp(0, np.exp2(s)) / np.log(2)
        styles = [
            (bgauss, BLUE, "-", "Gaussian, $T_\\nu(R)=e^{-R^2/2}$"),
            (bcauchy, INK, "--", "Planar Cauchy, $T_\\nu(R)=(1+R^2)^{-1/2}$"),
            (bq, ORANGE, "-.", "$\\rho_{1/2}$, $T_\\nu(R)=e^{-\\sqrt{\\log R}}$"),
            (bout, "#96565A", ":", "Outside (Q), $T_\\nu(R)=1/\\log R$"),
        ]
        for y, c, ls, label in styles:
            ax.plot(s, y, color=c, ls=ls, lw=1.7, label=label)
        ax.set_yscale("log")
        ax.set_xlim(2, 16)
        ax.set_ylim(0.95, 120000.0)
        ax.set_xlabel("Tail accuracy $s$, with $T_\\nu(R)\\leq 2^{-s}$")
        ax.set_ylabel("Radius encoding scale $\\log_2(1+R)$")
        ax.set_xticks([2, 4, 6, 8, 10, 12, 14, 16])
        ax.grid(axis="y", color="#E5EBED", lw=0.5)
        ax.tick_params(axis="y", which="minor", color="#A3B1B5")
        ax.legend(loc="upper left", frameon=False, fontsize=8.5, ncol=1)
        fig.subplots_adjust(left=0.13, right=0.97, bottom=0.21, top=0.95)
        save(fig, out, "tail_encoding")
