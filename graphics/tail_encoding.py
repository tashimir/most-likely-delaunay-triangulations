# In "Controlling escaping sites in the reduction for heavy-tailed laws", compare the radius encoding length for Gaussian, Cauchy and logarithmic tails.
from pathlib import Path
import math
import numpy as np
import matplotlib.pyplot as plt
import latex_style


def plot_style(ax):
    ax.spines[["top", "right"]].set_visible(False)
    ax.tick_params(labelsize=8, width=0.6, length=3)
    for k in ["left", "bottom"]:
        ax.spines[k].set_linewidth(0.6)


def tail_encoding(out):
    n = np.logspace(1, 6, 301)
    fig, ax = plt.subplots(figsize=(6.25, 2.68))
    radius_gauss = np.sqrt(2 * np.log(64 * n))
    radius_cauchy = np.sqrt((64 * n) ** 2 - 1)
    laws = [
        (np.log2(1 + radius_gauss), "Gaussian", "#245D87", "-", "o"),
        (np.log2(1 + radius_cauchy), "Cauchy", "#36745D", (0, (5, 2.2)), "s"),
    ]
    for gamma, color, style, marker in [
        (3, "#AD5428", (0, (5, 2, 1.5, 2)), "D"),
        (1, "#725082", (0, (1.5, 1.8)), "^"),
    ]:
        bits = np.logaddexp(0, (64 * n) ** (1 / gamma)) / math.log(2)
        laws.append((bits, r"$(\ln R)^{-%d}$" % gamma, color, style, marker))
    for bits, label, color, style, marker in laws:
        ax.plot(n, bits, color=color, lw=1.4, ls=style)
        ax.plot(
            n[-1],
            bits[-1],
            marker=marker,
            color=color,
            ms=4,
            mec="black",
            mew=0.35,
            clip_on=False,
        )
        ax.annotate(
            label,
            (n[-1], bits[-1]),
            xytext=(7, 0),
            textcoords="offset points",
            va="center",
            ha="left",
            fontsize=9,
            annotation_clip=False,
        )
    ax.set(xscale="log", yscale="log", xlim=(10, 1e6), ylim=(1.3, 2.1e8))
    ax.set_xlabel("Number of sites $n$", fontsize=9)
    ax.set_ylabel(r"Radius encoding scale $\log_2(1+R)$", fontsize=9)
    ax.set_title(
        r"Binary length of the radius for tail probability $1/(64n)$",
        loc="left",
        fontsize=10,
        pad=6,
    )
    ax.set_yticks([1e1, 1e3, 1e5, 1e7])
    ax.grid(axis="y", which="major", color="#DBE0E3", lw=0.55)
    plot_style(ax)
    fig.subplots_adjust(left=0.098, right=0.807, bottom=0.225, top=0.85)
    fig.savefig(out / "tail_encoding.pdf", facecolor="white")
    plt.close(fig)
