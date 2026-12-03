# In "Introduction", draw the orthographic density graphs, one vertical section, and their planar Delaunay and Voronoi diagrams.
import argparse
import json
import shutil
import subprocess
import tempfile
from pathlib import Path

import numpy as np
from PIL import Image

from ray_scene import render as render_surfaces


def clip(poly, normal, rhs):
    if not len(poly):
        return poly
    result = []
    for a, b in zip(poly, np.roll(poly, -1, axis=0)):
        fa = float(a @ normal - rhs)
        fb = float(b @ normal - rhs)
        ina = fa <= 1e-13
        inb = fb <= 1e-13
        if ina:
            result.append(a)
        if ina != inb:
            result.append(a + (b - a) * (fa / (fa - fb)))
    return np.array(result)


def coordinate(point):
    return f"({point[0]:.3f},{point[1]:.3f})"


def polyline(points):
    return "--".join(map(coordinate, points))


def diagram(scene, meta, work):
    centres = np.asarray(scene["centres"])
    edges = np.asarray(scene["centre_edges"])
    focus = meta["focus"][0]
    sigma = scene["sigma"]
    domain = np.asarray(meta["plane_polygon_xy"])
    lo, hi = domain.min(0), domain.max(0)
    cells = []
    segments = {}
    for index, centre in enumerate(centres):
        cell = domain.copy()
        for other, neighbour in enumerate(centres):
            if other != index:
                cell = clip(
                    cell,
                    2 * (neighbour - centre),
                    neighbour @ neighbour - centre @ centre,
                )
        cells.append(cell)
        for p, q in zip(cell, np.roll(cell, -1, axis=0)):
            if np.linalg.norm(q - p) < 1e-10:
                continue
            key = tuple(sorted((tuple(p.round(8)), tuple(q.round(8)))))
            segments.setdefault(key, []).append(index)
    width = 850
    height = round(width * (hi[1] - lo[1]) / (hi[0] - lo[0]))
    x = lo[0] + (np.arange(width) + 0.5) * (hi[0] - lo[0]) / width
    y = hi[1] - (np.arange(height) + 0.5) * (hi[1] - lo[1]) / height
    best = np.full((height, width), np.inf)
    owner = np.zeros(best.shape, dtype=int)
    for i, (cx, cy) in enumerate(centres):
        dist = (x - cx) ** 2 + (y[:, None] - cy) ** 2
        owner[dist < best] = i
        best = np.minimum(best, dist)
    envelope = np.exp(-best / (2 * sigma**2))
    cold = np.array([164, 190, 212])
    warm = np.array([214, 111, 65])
    colour = np.where((owner == focus)[:, :, None], warm, cold)
    rgb = 255 + (colour - 255) * envelope[:, :, None] ** 0.64
    rgb[owner == focus] = 0.86 * rgb[owner == focus] + 0.14 * np.array([244, 168, 102])
    Image.fromarray(np.uint8(rgb.round())).save(work / "map.png")
    camera = np.asarray(meta["camera"])
    extent = meta["extent"]
    pos = (np.array([60, 17]), 329 / (extent[1] - extent[0]))

    def project(p):
        u, v, _ = np.asarray(p) @ camera
        return pos[0] + pos[1] * np.array([u - extent[0], extent[3] - v])

    tex = [
        r"\documentclass[tikz,border=0pt]{standalone}",
        r"\usepackage[T1]{fontenc}\usepackage{lmodern,amsmath,amssymb,graphicx}",
        r"\usetikzlibrary{arrows.meta}",
        r"\definecolor{clay}{HTML}{B54A23}\definecolor{jade}{HTML}{31766B}",
        r"\definecolor{ink}{HTML}{293540}\definecolor{ice}{HTML}{DFEBF1}",
        r"\begin{document}\begin{tikzpicture}[x=1bp,y=-1bp,every node/.style={inner sep=0pt,outer sep=0pt,text=black},line cap=round,line join=round]",
        r"\path[use as bounding box] (0,0) rectangle (450,385.6);",
    ]

    def line(points, style):
        tex.append(r"\draw[" + style + "] " + polyline(points) + ";")

    def label(point, value, anchor="west", size=9.7):
        tex.append(
            r"\node[anchor="
            + anchor
            + r",font=\fontsize{"
            + f"{size:.2f}"
            + "}{"
            + f"{size * 1.15:.2f}"
            + r"}\selectfont] at "
            + coordinate(point)
            + " {"
            + value
            + "};"
        )

    def disk(point, radius, style):
        tex.append(
            r"\path["
            + style
            + "] "
            + coordinate(point)
            + f" circle[radius={radius}bp];"
        )

    def marker(point):
        disk(point, 2.95, "draw=ink,fill=white,line width=.75bp")
        disk(point, 1.70, "fill=clay")

    def image(name, point, width):
        tex.append(
            r"\node[anchor=north west] at "
            + coordinate(point)
            + r" {\includegraphics[width="
            + f"{width:.3f}bp"
            + "]{"
            + name
            + "}};"
        )

    label((9, 9), r"\textbf{(a)}\enspace Gaussian density at each of the 50 sites")
    image("landscape.png", pos[0], 329)
    origin = project([*lo, 0])
    axis_style = "draw=ink,line width=.67bp,-{Stealth[length=3.3bp,width=2.8bp]}"
    for i, name, delta, offset in [
        (0, "x", 0.16, (4, 4)),
        (1, "y", 0.16, (4, -1)),
        (2, "z", 0.13, (-3, -5)),
    ]:
        vector = np.r_[lo, 0.0]
        vector[i] += delta
        end = project(vector)
        line([origin, end], axis_style)
        label(end + offset, "$" + name + "$", "center", 9)
    label(origin + [-5, 5], "$O$", "east", 8.5)
    focus3 = project([*centres[focus], 0])
    cut = [
        project(
            [
                centres[focus, 0] + t * sigma,
                centres[focus, 1],
                meta["height_scale"] * np.exp(-t * t / 2),
            ]
        )
        for t in np.linspace(-2.85, 2.85, 70)
    ]
    line(cut, "draw=white,line width=2.45bp")
    line(cut, "draw=clay,line width=1.35bp")
    marker(focus3)
    label(focus3 + [-4, 10], r"$\mu_i$", "east", 9.6)
    tex.append(r"\begin{scope}[yshift=14bp]")
    label((9, 228), r"\textbf{(b)}\enspace Through the marked peak")
    label((151, 228), r"\textbf{(c)}\enspace Delaunay edges and Voronoi cells")
    mean = 70
    axis = 309
    half = 48
    peak = 51

    def profile(t):
        return (mean + half * t / 3.9, axis - peak * np.exp(-t * t / 2))

    profile_points = [profile(t) for t in np.linspace(-3.9, 3.9, 140)]
    tex.append(
        r"\path[fill=clay!10] "
        + polyline([(mean - half, axis), *profile_points, (mean + half, axis)])
        + "--cycle;"
    )
    line([(mean - half, axis), (mean + half + 6, axis)], axis_style)
    line([(mean - half, axis), (mean - half, axis - peak - 8)], axis_style)
    line(
        [(mean - half - 2, axis - peak), (mean - half + 2, axis - peak)],
        "draw=ink,line width=.55bp",
    )
    label((mean - half - 5, axis - peak), "$1$", "east", 9)
    label((mean - half - 2, axis - peak - 11), "$z$", "south", 9)
    label((mean + half + 8, axis), "$x$", "west", 9)
    line(
        [(mean, axis), (mean, axis - peak)],
        "draw=black!55,dash pattern=on 1bp off 1.7bp,line width=.6bp",
    )
    line(profile_points, "draw=clay,line width=1.40bp")
    marker((mean, axis))
    label((mean - 3, axis + 6), "$x_i$", "north east", 9)
    dx = half / 3.9
    xone, zone = profile(1)
    line(
        [(xone, axis), (xone, zone)],
        "draw=clay!75,dash pattern=on 1bp off 1.7bp,line width=.62bp",
    )
    line([(mean, axis + 15), (xone, axis + 15)], "draw=ink,line width=.65bp")
    for xp in (mean, xone):
        line([(xp, axis + 13), (xp, axis + 17)], "draw=ink,line width=.65bp")
    label((mean + dx / 2, axis + 17), r"$\sigma$", "north", 9.5)
    label((10, 356), r"$z=\exp\!\left(-\dfrac{(x-x_i)^2}{2\sigma^2}\right)$", size=9.1)
    label((10, 383), r"$\sigma=0.025$ at every site", size=9.4)
    top = np.array([157, 244])
    width2 = 146
    scale = width2 / (hi[0] - lo[0])

    def planar(p):
        return top + scale * np.array([p[0] - lo[0], hi[1] - p[1]])

    image("map.png", top, width2)
    dt = "draw=ink,dash pattern=on 1.95bp off 1.5bp,line width=.62bp"
    vor = "draw=jade,line width=.56bp"
    corners = list(map(planar, domain))
    line([*corners, corners[0]], "draw=ink!32,line width=.42bp")
    for (p, q), indices in segments.items():
        if len(indices) == 2:
            line(
                [planar(p), planar(q)],
                vor if focus not in indices else "draw=jade,line width=1bp",
            )
    for i, j in edges:
        line([planar(centres[i]), planar(centres[j])], dt)
    for centre in centres:
        disk(planar(centre), 1.15, "fill=ink,draw=white,line width=.19bp")
    fp = planar(centres[focus])
    marker(fp)
    other = min(
        (j if i == focus else i for i, j in edges if focus in (i, j)),
        key=lambda j: np.linalg.norm(centres[j] - centres[focus]),
    )
    pair = {focus, other}
    middle = (centres[focus] + centres[other]) / 2
    centre_zoom = np.array([375, 305])
    scale_zoom = 450
    limits = (centre_zoom - [50, 51], centre_zoom + [50, 51])

    def detail(p):
        return centre_zoom + scale_zoom * (np.asarray(p) - middle) * [1, -1]

    bounds = [middle + (p - centre_zoom) / scale_zoom * [1, -1] for p in limits]
    box = list(map(planar, bounds))
    for x in (0, 1):
        for y in (0, 1):
            p = np.array([box[x][0], box[y][1]])
            line(
                [p + [0, 4 * (1 - 2 * y)], p, p + [4 * (1 - 2 * x), 0]],
                "preaction={draw=white,line width=1.6bp},draw=ink!69,line width=.65bp",
            )
    tex.append(
        r"\begin{scope}\clip "
        + coordinate(limits[0])
        + " rectangle "
        + coordinate(limits[1])
        + ";"
    )
    tex.append(
        r"\path[fill=clay!13] " + polyline(list(map(detail, cells[focus]))) + "--cycle;"
    )
    for (p, q), indices in segments.items():
        if len(indices) == 2:
            line(
                [detail(p), detail(q)],
                (
                    "draw=jade,line width=1.55bp"
                    if set(indices) == pair
                    else "draw=jade!79,line width=.68bp"
                ),
            )
    for i, j in edges:
        line(
            [detail(centres[i]), detail(centres[j])],
            (
                "draw=ink,line width=1.0bp,dash pattern=on 3bp off 2bp"
                if {i, j} == pair
                else "draw=ink!55,line width=.62bp,dash pattern=on 2bp off 1.7bp"
            ),
        )
    neighbour_ridges = [
        (np.array(p), np.array(q))
        for (p, q), adj in segments.items()
        if set(adj) == pair
    ]
    a, b = neighbour_ridges[0]
    assert abs(np.dot(centres[other] - centres[focus], b - a)) < 1e-7
    assert np.dot(middle - a, middle - b) < 0
    v = detail(centres[other]) - detail(centres[focus])
    v /= np.linalg.norm(v)
    perp = np.array([v[1], -v[0]])
    line(
        [
            centre_zoom + 4.4 * v,
            centre_zoom + 4.4 * (v + perp),
            centre_zoom + 4.4 * perp,
        ],
        "draw=ink,line width=.6bp",
    )
    for p in centres:
        disk(detail(p), 1.45, "fill=ink")
    marker(detail(centres[focus]))
    label(detail(centres[focus]) + [-3, 7], r"$\mu_i$", "north east", 9)
    label(detail(centres[other]) + [6.3, 12.5], r"$\mu_j$", "west", 9)
    tex.append(r"\end{scope}")
    tex.append(
        r"\draw[draw=ink!55,line width=.55bp] "
        + coordinate(limits[0])
        + " rectangle "
        + coordinate(limits[1])
        + ";"
    )
    label((375, 247), "A neighbouring pair, enlarged", "center", 8.9)
    label((375, 366), "Their densities agree along", "center", 8.9)
    label((375, 377), "the shared cell boundary.", "center", 8.9)
    base = planar(lo) + np.array([-5, 2.5])
    for delta, name, offset in [
        ([10, 0], "x", [3.5, 1.4]),
        ([0, -10], "y", [-2.8, -3.6]),
    ]:
        line([base, base + delta], axis_style)
        label(base + delta + offset, "$" + name + "$", "center", 8.1)
    for xx, st, yy in [(162, dt, 394), (251, vor, 394)]:
        line([(xx, yy), (xx + 19, yy)], st)
    label((184, 394), "Delaunay", size=8.7)
    label((274, 394), "Voronoi", size=8.7)
    tex.append(r"\end{scope}\end{tikzpicture}\end{document}")
    return "\n".join(tex)


def render(scene, output, width=2200):
    output = Path(output).resolve()
    output.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        meta = render_surfaces(
            scene,
            work,
            width=width,
            tint_rgb=(0.15, 0.43, 0.65),
            focus_rgb=(0.80, 0.24, 0.09),
            plane_fill=0.042,
            plane_outline=0.32,
            alpha=0.62,
            cap=0.55,
            guide_alpha=0.56,
            meridians=8,
        )
        (work / "scene_soft.png").rename(work / "landscape.png")
        (work / "figure.tex").write_text(diagram(scene, meta, work), encoding="utf8")
        process = subprocess.run(
            ["pdflatex", "-interaction=nonstopmode", "-halt-on-error", "figure.tex"],
            cwd=work,
            capture_output=True,
        )
        if process.returncode:
            raise RuntimeError(process.stdout.decode(errors="replace")[-4500:])
        shutil.copyfile(work / "figure.pdf", output / "gaussian_density_scene.pdf")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("scene", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--width", type=int, default=2200)
    args = parser.parse_args()
    render(json.loads(args.scene.read_text(encoding="utf8")), args.output, args.width)
