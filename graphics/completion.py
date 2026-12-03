# In "Completing the subdivision and stabilizing the geometry", draw an exterior face before and after completion and the two seven-site triangulations.
from pathlib import Path
import json
import numpy as np
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import latex_style
from matplotlib.patches import Circle, Polygon
from matplotlib.collections import LineCollection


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
    plt.close(fig)


def draw_octagon(ax, completed):
    centres = ((0, 0), (2, 0), (4, 0), (4, 2), (4, 4), (2, 4), (0, 4), (0, 2))
    boundary = np.array(((1, 0), (3, 0), (4, 1), (4, 3), (3, 4), (1, 4), (0, 3), (0, 1)))
    site = np.array((79 / 37, 77 / 37))
    ax.set(xlim=(-1.05, 5.05), ylim=(-1.05, 5.05), aspect="equal")
    ax.axis("off")
    for centre in centres:
        ax.add_patch(Circle(centre, 1, facecolor="#E8EEF1", edgecolor="#98A5AD", lw=0.55))
    ax.add_patch(Polygon(boundary, fill=False, edgecolor=INK, lw=1.05, zorder=3))
    if completed:
        segments = np.array([[site, vertex] for vertex in boundary])
        ax.add_collection(LineCollection(segments, colors=BLUE, linewidths=0.95, zorder=2))
        ax.scatter(*site, s=44, marker="D", c=ORANGE, edgecolors=INK, linewidths=0.6, zorder=5)
    else:
        ax.add_patch(Circle((2, 2), np.sqrt(5), fill=False, edgecolor=BLUE, lw=1.05,
                            ls=(0, (3, 2)), zorder=2))
    ax.scatter(boundary[:, 0], boundary[:, 1], s=13, c=INK, zorder=4)


def render_completion(data, out):
    with plt.rc_context(STYLE):
        fig = plt.figure(figsize=(6.25, 3.86))
        top = [fig.add_axes([x, 0.505, 0.432, 0.408]) for x in (0.034, 0.534)]
        for j, ax in enumerate(top):
            draw_octagon(ax, j == 1)
            ax.set_title(("(a) An unwanted cocircular face", "(b) Insert one site")[j], fontsize=9, pad=3)
        axs = [fig.add_axes([x, 0.024, 0.432, 0.395]) for x in (0.034, 0.534)]
        base = np.array(data["base_points"])
        for k, ax in enumerate(axs, start=1):
            pts = np.array(data["variants"][k - 1]["points"])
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
            v = data["variants"][k - 1]
            ax.add_collection(
                LineCollection(
                    pts[np.array(v["edges"])], colors=GRAY, linewidths=0.6
                )
            )
            for face in v["local_faces"]:
                ax.add_patch(
                    Polygon(
                        pts[face],
                        facecolor=("#CCE3F2" if k == 1 else "#FBE0C8"),
                        edgecolor="none",
                        zorder=1,
                    )
                )
            diag = pts[v["selected_diagonal"]]
            ax.plot(
                diag[:, 0],
                diag[:, 1],
                color=BLUE if k == 1 else ORANGE,
                lw=2.15,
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
            zoom = ax.inset_axes([0.73, 0.61, 0.28, 0.37])
            zoom.set(xlim=(-0.105, 0.105), ylim=(-1.115, -0.885), aspect="equal")
            zoom.axis("off")
            zoom.add_patch(
                Circle(
                    (0, 0), 1, fill=False, edgecolor=GRAY, lw=0.8, ls=(0, (2, 1.5))
                )
            )
            zoom.plot(*base[3], "o", ms=4.0, mfc="white", mec=INK, mew=0.65)
            zoom.annotate(
                "",
                xy=pts[3],
                xytext=base[3],
                arrowprops={
                    "arrowstyle": "-|>",
                    "lw": 1.15,
                    "color": BLUE if k == 1 else ORANGE,
                    "shrinkA": 1.5,
                    "shrinkB": 1.5,
                },
            )
            zoom.plot(*pts[3], "o", ms=3.2, color=INK)
            if k == 2:
                ax.plot(diag[:, 0], diag[:, 1], color="white", lw=0.42, zorder=4)
            ax.set_title(("(c) Move $D$ inward", "(d) Move $D$ outward")[k - 1],
                         fontsize=9, pad=2)
        save(fig, out, "completion")
