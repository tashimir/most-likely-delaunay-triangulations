# Render the planar maximum-density envelope and its Voronoi boundaries.
from pathlib import Path
import json
import numpy as np
from PIL import Image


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


def green_rgb(value, tint):
    strength = np.sqrt(np.clip(value, 0, 1))
    return 1 - strength[..., None] * (1 - np.asarray(tint))


def render(scene, meta, out, width=900):
    out = Path(out)
    out.mkdir(exist_ok=True, parents=True)
    c = np.asarray(scene["centres"])
    sigma = scene["sigma"]
    polygon = np.asarray(meta["plane_polygon_xy"])
    origin = polygon[0]
    lo = polygon.min(0)
    hi = polygon.max(0)
    height = int(round(width * (hi[1] - lo[1]) / (hi[0] - lo[0])))
    x = lo[0] + (np.arange(width) + 0.5) * (hi[0] - lo[0]) / width
    y = hi[1] - (np.arange(height) + 0.5) * (hi[1] - lo[1]) / height
    xx, yy = np.meshgrid(x, y)
    minimum = np.full(xx.shape, np.inf)
    owner = np.zeros(xx.shape, np.uint16)
    for i, ci in enumerate(c):
        distance = (xx - ci[0]) ** 2 + (yy - ci[1]) ** 2
        better = distance < minimum
        minimum = np.minimum(minimum, distance)
        owner[better] = i
    maximum = np.exp(-minimum / (2 * sigma * sigma))
    tints = np.broadcast_to(
        np.asarray(meta["surface_tint_rgb"]), maximum.shape + (3,)
    ).copy()
    tints[owner == meta["focus"][0]] = meta["focus_rgb"]
    rgb = green_rgb(maximum, tints)
    Image.fromarray(np.uint8(np.clip(rgb, 0, 1) * 255)).save(out / "xy_envelope.png")
    np.savez_compressed(
        out / "xy_envelope.npz",
        x=x - origin[0],
        y=y - origin[1],
        maximum=maximum,
        owner=owner,
    )
    cells = []
    unique = {}
    for i, ci in enumerate(c):
        cell = polygon.copy()
        for j, cj in enumerate(c):
            if i != j:
                cell = clip(cell, 2 * (cj - ci), float(cj @ cj - ci @ ci))
        local = cell - origin
        cells.append(local.tolist())
        for a, b in zip(local, np.roll(local, -1, axis=0)):
            if np.linalg.norm(a - b) < 1e-12:
                continue
            key = tuple(sorted((tuple(np.round(a, 10)), tuple(np.round(b, 10)))))
            unique[key] = [a.tolist(), b.tolist()]
    arcs = []
    for row in meta["level_records"]:
        k = row["level"]
        radius = row["radius"]
        for i, ci in enumerate(c):
            breaks = [0.0, 2 * np.pi]
            for j, cj in enumerate(c):
                delta = cj - ci
                distance = np.linalg.norm(delta)
                if i != j and distance < 2 * radius:
                    phi = np.arctan2(delta[1], delta[0])
                    angle = np.arccos(distance / (2 * radius))
                    breaks.extend(
                        [(phi - angle) % (2 * np.pi), (phi + angle) % (2 * np.pi)]
                    )
            breaks = sorted(set(breaks))
            intervals = []
            for a, b in zip(breaks[:-1], breaks[1:]):
                mid = (a + b) / 2
                point = ci + radius * np.array([np.cos(mid), np.sin(mid)])
                if np.all(np.sum((point - c) ** 2, axis=1) >= radius * radius - 1e-13):
                    if intervals and abs(intervals[-1][1] - a) < 1e-13:
                        intervals[-1][1] = b
                    else:
                        intervals.append([a, b])
            pieces = []
            for a, b in intervals:
                angles = np.linspace(
                    a, b, max(2, int(np.ceil((b - a) / (np.pi / 180))) + 1)
                )
                pts = ci - origin + radius * np.c_[np.cos(angles), np.sin(angles)]
                pieces.append(pts.tolist())
            arcs.append(
                {
                    "site": i,
                    "pieces": pieces,
                    "level": k,
                    "radius_sigma": row["radius_sigma"],
                    "alpha": row["alpha"],
                }
            )
    record = {
        "schema": "gaussian-maximum-map",
        "origin_raw_xy": origin.tolist(),
        "extent_local": [0, float(hi[0] - lo[0]), 0, float(hi[1] - lo[1])],
        "centres_local": (c - origin).tolist(),
        "cells_local": cells,
        "voronoi_segments_local": list(unique.values()),
        "levels": meta["section_levels"],
        "level_arcs_local": arcs,
        "sigma": sigma,
        "width": width,
        "height": height,
        "color_quantity": "max_i exp(-distance_to_centre_i^2/(2*sigma^2))",
        "color_mapping": "white to the dominant site hue (green or red), sqrt of normalized value",
        "single_owner_for_pixel_ties": "smallest site index",
        "inset_level_curves": "individual circles clipped to their nearest-site cells",
        "arc_clipping": "analytic circle-bisector intersection angles, floating-point evaluation",
        "maximum_arc_sampling_step_radians": float(np.pi / 180),
    }
    (out / "xy_envelope.json").write_text(json.dumps(record, indent=2))
    print("XY_MAP_READY", width, height, len(unique))


if __name__ == "__main__":
    import sys

    scene = json.loads(Path(sys.argv[1]).read_text())
    meta = json.loads((Path(sys.argv[2]) / "scene_soft.json").read_text())
    render(scene, meta, sys.argv[2])
