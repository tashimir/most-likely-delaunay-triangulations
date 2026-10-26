# Draw independent repetition and the resulting probability bound.
from pathlib import Path
import argparse, json
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch
import latex_style

BLUE = "#2875B7"
LIGHT_BLUE = "#E9F3F9"
ORANGE = "#DB7627"
LIGHT_ORANGE = "#FFF0DF"


def diagram(ax):
    ax.set(xlim=(0, 1), ylim=(0, 1))
    ax.axis("off")
    ax.text(0, 1.025, "(a) Repeat the entire candidate list", fontsize=9.4, va="bottom")
    ax.text(0.6, 0.955, "Parameter choices", ha="center", fontsize=8.6)
    xs = [0.32, 0.6, 0.88]
    for x, label in zip(xs, ["$1$", "Suitable", "$B$"]):
        ax.text(x, 0.885, label, ha="center", fontsize=9)
    ys = [0.77, 0.59, 0.3]
    ax.text(0.015, 0.885, "Repetition", fontsize=8.4, ha="left")
    for y, rep in zip(ys, ["$1$", "$2$", "$r$"]):
        ax.text(0.1, y, rep, ha="center", va="center", fontsize=9)
        for col, x in enumerate(xs):
            selected = col == 1
            ax.add_patch(
                FancyBboxPatch(
                    (x - 0.105, y - 0.066),
                    0.21,
                    0.132,
                    boxstyle="round,pad=0.008,rounding_size=.009",
                    ec=ORANGE if selected else BLUE,
                    fc=LIGHT_ORANGE if selected else LIGHT_BLUE,
                    lw=1.05 if selected else 0.65,
                )
            )
            ax.text(x, y, "Block", fontsize=8.5, ha="center", va="center")
        for x in [0.46, 0.74]:
            ax.text(x, y, "$\\cdots$", ha="center", va="center", fontsize=8)
    for x in [0.1] + xs:
        ax.text(x, 0.435, "$\\vdots$", ha="center", va="center", fontsize=10)
    ax.text(
        0.6, 0.165, "The highlighted choice is suitable.", ha="center", fontsize=8.0
    )
    ax.text(0.6, 0.112, "The reduction uses every choice.", ha="center", fontsize=8.0)
    ax.annotate(
        "",
        xy=(0.6, -0.005),
        xytext=(0.6, 0.075),
        arrowprops={"arrowstyle": "->", "lw": 0.75, "color": "black"},
        annotation_clip=False,
    )
    ax.text(0.6, -0.07, "One joint geometric completion", ha="center", fontsize=8.5)


def plot_bound(ax):
    r = np.arange(0, 41)
    bound = 0.9**r
    ax.plot(r, bound, color=BLUE, lw=1.05)
    ax.scatter(r, bound, color=BLUE, s=6, linewidths=0)
    ax.axhline(0.125, color="#555555", ls=(0, (3, 2.5)), lw=0.7)
    ax.text(1.2, 0.16, "Target $c/4$", fontsize=8.0, ha="left", va="bottom")
    ax.annotate(
        "$0.9^r$",
        xy=(7, 0.9**7),
        xytext=(16, 0.68),
        fontsize=10,
        arrowprops={"arrowstyle": "-", "lw": 0.55, "color": "black"},
    )
    ax.scatter([30], [0.9**30], s=22, color=ORANGE, zorder=5)
    ax.annotate(
        "$r=30$: $0.0424$",
        xy=(30, 0.9**30),
        xytext=(19, 0.34),
        fontsize=8.2,
        arrowprops={"arrowstyle": "-", "lw": 0.6, "color": "black"},
    )
    ax.set(
        xlim=(0, 40),
        ylim=(-0.015, 1.04),
        xticks=[0, 10, 20, 30, 40],
        yticks=[0, 0.5, 1],
    )
    ax.set_xlabel("Independent repetitions $r$", fontsize=8.5, labelpad=4)
    ax.set_ylabel("Upper bound on relative probability", fontsize=8.4, labelpad=5)
    ax.set_title("(b) Each failed vector", loc="left", fontsize=9.4, pad=13)
    ax.tick_params(labelsize=8, width=0.6, length=3)
    ax.spines[["top", "right"]].set_visible(False)
    for k in ["left", "bottom"]:
        ax.spines[k].set_linewidth(0.6)


def render(out):
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    with plt.rc_context({"font.family": "serif", "font.serif": [], "font.size": 9}):
        fig = plt.figure(figsize=(6.25, 3.5))
        diagram(fig.add_axes([0.02, 0.25, 0.48, 0.64]))
        plot_bound(fig.add_axes([0.64, 0.27, 0.33, 0.62]))
        fig.text(
            0.7,
            0.105,
            "Illustration: $\\beta=0.1$, $c=1/2$.",
            fontsize=8.5,
            ha="center",
        )
        fig.savefig(out / "amplification.pdf", facecolor="white")
        fig.savefig(out / "amplification.png", facecolor="white")
        plt.close(fig)
    (out / "amplification_metadata.json").write_text(
        json.dumps(
            {
                "interpretation": "Each plotted ordinate bounds the relative probability of one failed vector in the independent linear model.",
                "columns": "All B scale-field parameter choices. The highlighted suitable column is named directly, without another index.",
                "rows": "Independent repetitions with the same parameters and disjoint noises.",
                "highlight": "One suitable choice, marked for exposition only; the reduction does not identify it and other choices may be suitable.",
                "completion": "One geometric completion of all rB blocks.",
                "beta": 0.1,
                "c": 0.5,
                "chosen_r": 30,
                "chosen_bound": 0.9**30,
                "target": 0.125,
                "first_integer_below_target": int(
                    np.flatnonzero(0.9 ** np.arange(41) < 0.125)[0]
                ),
                "integer_abscissae": True,
                "curve_is_not_empirical": True,
                "font": "Latin Modern via pdfLaTeX",
                "text_colour": "black",
            },
            indent=2,
        ),
        encoding="utf-8",
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("out")
    a = p.parse_args()
    render(a.out)
