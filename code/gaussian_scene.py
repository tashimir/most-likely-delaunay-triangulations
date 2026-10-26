# Compose Gaussian density surfaces and sections in stacked or horizontal layouts.
from pathlib import Path
import argparse
import hashlib
import json
import numpy as np
from PIL import Image
import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection
import latex_style
from xy_envelope import green_rgb


def arrow(ax, start, end, width=0.65, size=7):
    ax.annotate(
        "",
        xy=end,
        xytext=start,
        arrowprops={
            "arrowstyle": "->",
            "lw": width,
            "color": "black",
            "shrinkA": 0,
            "shrinkB": 0,
            "mutation_scale": size,
        },
        annotation_clip=False,
    )


def render(source, output, layout):
    source, output = (Path(source), Path(output))
    surfaces = source / "surfaces"
    scene = json.loads((source / "scene.json").read_text(encoding="utf-8"))
    meta = json.loads((surfaces / "scene_soft.json").read_text(encoding="utf-8"))
    xy = json.loads((surfaces / "xy_envelope.json").read_text(encoding="utf-8"))
    cam = np.asarray(meta["camera"])
    extent = meta["extent"]
    raw = np.asarray(scene["centres"])
    origin = np.asarray(meta["plane_polygon_xy"][0])
    centres = raw - origin
    focus = meta["focus"][0]
    sigma = scene["sigma"]
    green, red = (meta["surface_tint_rgb"], meta["focus_rgb"])
    horizontal = layout == "horizontal"
    font = 10.3 if horizontal else 9
    if layout == "stacked":
        size = (6.25, 5.55)
        main_box = [0.035, 0.395, 0.955, 0.565]
        xz_box = [0.075, 0.135, 0.4, 0.205]
        xy_box = [0.6, 0.03, 0.355, 0.345]
        bar_box = [0.085, 0.025, 0.25, 0.022]
        key_box = [0.085, 0.092, 0.39, 0.025]
        formula_y = 0.992
    elif layout == "horizontal":
        size = (6.25, 2.48)
        main_box = [0.025, 0.12, 0.475, 0.76]
        xz_box = [0.535, 0.27, 0.18, 0.35]
        xy_box = [0.74, 0.19, 0.23, 0.61]
        bar_box = [0.755, 0.068, 0.19, 0.028]
        key_box = [0.07, 0.025, 0.38, 0.055]
        formula_y = 0.98
    else:
        raise ValueError("Choose the stacked or horizontal layout.")
    fig = plt.figure(figsize=size, facecolor="white")
    main = fig.add_axes(main_box)
    main.set_aspect("equal")
    main.axis("off")
    main.imshow(
        Image.open(surfaces / "scene_soft.png"),
        extent=extent,
        origin="upper",
        interpolation="none",
    )
    main.set_xlim(extent[:2])
    main.set_ylim(extent[2:])

    def project(point):
        return np.r_[point, 0] @ cam

    point = project(raw[focus])
    main.plot(
        point[0], point[1], "o", color=red, ms=2.4 if horizontal else 2.8, zorder=5
    )
    main.annotate(
        "$\\mu_i$",
        xy=point[:2],
        xytext=(point[0] + 0.02, point[1] - 0.04),
        fontsize=font,
        ha="center",
        va="top",
    )
    anchor = project(origin)[:2]
    for dimension, label, scale in [(0, "x", 0.175), (1, "y", 0.175), (2, "z", 0.15)]:
        target = anchor + scale * cam[dimension, :2]
        arrow(main, anchor, target, width=0.65, size=7)
        dx, dy = {"x": (0.018, -0.018), "y": (0.018, 0.015), "z": (-0.026, 0.012)}[
            label
        ]
        main.text(
            target[0] + dx,
            target[1] + dy,
            "$" + label + "$",
            fontsize=font,
            va="center",
        )
    main.text(
        anchor[0] - 0.024, anchor[1] - 0.023, "$O$", fontsize=font, ha="right", va="top"
    )
    formula = "$z=g_i(x,y)=\\exp\\!\\left(-\\|(x,y)-\\mu_i\\|^2/(2\\sigma^2)\\right),\\quad\\sigma=0.025$"
    fig.text(0.5, formula_y, formula, fontsize=font, va="top", ha="center")
    section = fig.add_axes(xz_box, facecolor="none")
    mean = centres[focus, 0]
    t = np.linspace(-4.25, 4.25, 1001)
    x, z = (mean + sigma * t, np.exp(-t * t / 2))
    left, right = (x[0], x[-1])
    section.fill_between(x, 0, z, color=red, alpha=0.11, lw=0)
    section.plot(x, z, color=red, lw=1.0)
    section.plot([mean, mean], [0, 1], color="black", lw=0.5, dashes=(1.3, 1.6))
    section.plot(mean, 0, "o", color=red, markersize=3.2, clip_on=False, zorder=8)
    section.set_xlim(left, right)
    section.set_ylim(-0.06, 1.12)
    section.axis("off")
    arrow(section, (left, 0), (right + 0.005, 0), size=6.5)
    arrow(section, (left, 0), (left, 1.13), size=6.5)
    section.plot(
        [left - 0.002, left + 0.002], [1, 1], color="black", lw=0.5, clip_on=False
    )
    section.text(left - 0.007, 1, "$1$", ha="right", va="center", fontsize=font - 0.6)
    section.text(mean, -0.08, "$x_i$", ha="center", va="top", fontsize=font)
    section.text(right + 0.012, 0.08, "$x$", ha="left", va="center", fontsize=font)
    section.text(left - 0.007, 1.15, "$z$", ha="right", va="center", fontsize=font)
    section.text(
        0.5, 1.09, "$y=y_i$", transform=section.transAxes, ha="center", fontsize=font
    )
    plan = fig.add_axes(xy_box)
    plan.set_aspect("equal")
    ex = xy["extent_local"]
    plan.imshow(
        Image.open(surfaces / "xy_envelope.png"),
        extent=ex,
        origin="upper",
        interpolation="none",
    )
    plan.add_collection(
        LineCollection(
            xy["voronoi_segments_local"],
            colors=[green],
            linewidths=0.43,
            linestyles=(0, (2.5, 2.3)),
            alpha=0.93,
        )
    )
    plan.add_collection(
        LineCollection(
            centres[np.asarray(scene["centre_edges"])],
            colors="black",
            linewidths=0.37,
            linestyles=(0, (4.4, 4.25)),
        )
    )
    for arcs in xy["level_arcs_local"]:
        colour = 0.6 * np.asarray(red if arcs["site"] == focus else green)
        if arcs["pieces"]:
            plan.add_collection(
                LineCollection(
                    arcs["pieces"],
                    colors=[colour],
                    linewidths=0.26,
                    alpha=0.45 * arcs["alpha"],
                )
            )
    plan.plot(centres[:, 0], centres[:, 1], ".", color="black", ms=1.7)
    plan.plot(centres[focus, 0], centres[focus, 1], "o", color=red, ms=2.8)
    plan.set_xlim(ex[:2])
    plan.set_ylim(ex[2:])
    plan.axis("off")
    arrow(plan, (0, 0), (ex[1] * 1.035, 0), width=0.6, size=6.5)
    arrow(plan, (0, 0), (0, ex[3] * 1.04), width=0.6, size=6.5)
    plan.text(-0.025, -0.018, "$O$", fontsize=font - 0.3, ha="right", va="top")
    plan.text(ex[1] * 1.055, 0, "$x$", fontsize=font, va="center")
    plan.text(-0.016, ex[3], "$y$", fontsize=font, ha="right", va="center")
    bar = fig.add_axes(bar_box)
    values = np.linspace(0, 1, 256)
    stripes = np.stack([green_rgb(values, green), green_rgb(values, red)])
    bar.imshow(
        stripes,
        extent=[0, 1, 0, 2],
        aspect="auto",
        origin="upper",
        interpolation="nearest",
    )
    bar.set_yticks([])
    bar.set_xticks([0, 1])
    bar.tick_params(labelsize=font - 1, length=1.5, width=0.4, pad=1)
    for spine in bar.spines.values():
        spine.set_linewidth(0.4)
    bar.text(
        0.5,
        1.7 if horizontal else 1.15,
        "$\\max_i g_i(x,y)$",
        fontsize=font - 1,
        transform=bar.transAxes,
        ha="center",
        va="bottom",
    )
    key = fig.add_axes(key_box)
    key.set_xlim(0, 1)
    key.set_ylim(0, 1)
    key.axis("off")
    key.plot([0, 0.1], [0.5, 0.5], color="black", lw=0.6, dashes=(2.5, 2.4))
    key.text(0.14, 0.5, "Delaunay", fontsize=font - 1, va="center")
    key.plot(
        [0.58, 0.68], [0.5, 0.5], color=green, lw=0.43, alpha=0.93, dashes=(2.5, 2.3)
    )
    key.text(0.72, 0.5, "Voronoi", fontsize=font - 1, va="center")
    fig.canvas.draw()
    if horizontal:
        for label, x in [
            ("(a)", 0.035),
            ("(b)", 0.525 if layout == "horizontal" else 0.49),
            ("(c)", 0.74 if layout == "horizontal" else 0.725),
        ]:
            fig.text(x, 0.875, label, fontsize=font, va="top")
    else:
        fig.text(0.035, 0.95, "(a)", fontsize=font, va="top")
        fig.text(0.02, 0.375, "(b)", fontsize=font, va="top")
        fig.text(0.565, 0.375, "(c)", fontsize=font, va="top")
    axes = {}
    for name, ax in [("a", main), ("b", section), ("c", plan)]:
        box = ax.get_position()
        axes[name] = {
            "bounds": list(box.bounds),
            "size_inches": [box.width * size[0], box.height * size[1]],
        }
    output.mkdir(parents=True, exist_ok=True)
    fig.savefig(output / "gaussian_density_scene.pdf", dpi=500, facecolor="white")
    fig.savefig(output / "gaussian_density_scene.png", dpi=200, facecolor="white")
    plt.close(fig)
    evidence = {
        "layout": layout,
        "size_inches": size,
        "axes": axes,
        "site_count": len(raw),
        "sigma": sigma,
        "font_size_points": font,
        "source_hashes": {
            name: hashlib.sha256((source / name).read_bytes()).hexdigest()
            for name in [
                "scene.json",
                "surfaces/scene_soft.png",
                "surfaces/scene_soft.json",
                "surfaces/xy_envelope.png",
                "surfaces/xy_envelope.json",
            ]
        },
        "equal_aspect_in_a_and_c": True,
        "formula": "exp(-squared_euclidean_distance/(2*sigma**2))",
    }
    (output / "gaussian_density_scene_metadata.json").write_text(
        json.dumps(evidence, indent=2) + "\n"
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("source")
    parser.add_argument("output")
    parser.add_argument(
        "--layout", choices=["stacked", "horizontal"], default="stacked"
    )
    arguments = parser.parse_args()
    render(arguments.source, arguments.output, arguments.layout)
