# In "The most probable convex hull", check the Gaussian boundary caps and their nested triangles with rational arithmetic.
import argparse
from fractions import Fraction as F
from hashlib import sha256
import json
from math import isqrt
from pathlib import Path
import re


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sub(p, q):
    return (p[0] - q[0], p[1] - q[1])


def dot(p, q):
    return p[0] * q[0] + p[1] * q[1]


def det(p, q):
    return p[0] * q[1] - p[1] * q[0]


def turn(p, q, r):
    return det(sub(q, p), sub(r, p))


def middle(p, q):
    return ((p[0] + q[0]) / 2, (p[1] + q[1]) / 2)


def norm(p):
    squared = dot(p, p)
    result = F(isqrt(squared.numerator), isqrt(squared.denominator))
    require(
        result**2 == squared, "Figure metric length must have a rational square root"
    )
    return result


def twice_area(poly):
    return abs(sum(det(p, q) for p, q in zip(poly, poly[1:] + poly[:1])))


def strictly_inside(p, poly):
    signs = [turn(a, b, p) for a, b in zip(poly, poly[1:] + poly[:1])]
    return all(v > 0 for v in signs) or all(v < 0 for v in signs)


def convex_hull(points):
    def chain(vertices):
        hull = []
        for p in vertices:
            while len(hull) >= 2 and turn(hull[-2], hull[-1], p) <= 0:
                hull.pop()
            hull.append(p)
        return hull

    order = sorted(set(points))
    return chain(order)[:-1] + chain(reversed(order))[:-1]


def same_cycle(actual, expected):
    if len(actual) != len(expected) or expected[0] not in actual:
        return False
    k = actual.index(expected[0])
    return actual[k:] + actual[:k] == expected


def read_geometry(source):
    tex = re.sub(r"(?<!\\)%[^\n]*", "", source.read_text(encoding="utf-8"))
    number = r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)"
    coordinate = (
        rf"\\coordinate\s*\(([\w-]+)\)\s*at\s*\(\s*({number})\s*,\s*({number})\s*\)\s*;"
    )
    coords = {}
    for name, x, y in re.findall(coordinate, tex):
        require(name not in coords, f"Repeated coordinate {name}")
        coords[name] = F(x), F(y)
    required = "a b c d e f g origin one two three four probe l r m small large probezoom normalend"
    require(
        all(name in coords for name in required.split()),
        "Missing named geometric coordinate",
    )
    require(
        "raytip" in coords or "rayend" in coords,
        "The outward direction needs a named arrow tip",
    )
    return tex, coords


def check_painted_regions(tex, c):
    flat = re.sub(r"\s+", "", tex)

    def locate(command, geometry, style=None):
        options = r"[^;]*?" if style is None else re.escape(style)
        pattern = rf"\\{command}\[{options}\]{re.escape(geometry)}"
        found = re.search(pattern, flat)
        require(found, f"Drawing command {command} with path {geometry} is missing")
        return found.start()

    locate("fill", "(a)--(b)--(c)--(d)--(e)--(f)--(g)--cycle;", "core")
    locate("fill", "(a)--(one)--(b)--cycle(c)--(three)--(d)--cycle;", "fill=cap")
    outline = []
    first_view = flat.split(r"\begin{scope}", maxsplit=1)[0]
    for style, path in re.findall(r"\\draw\[([^;]+?)\]([^;]+);", first_view):
        if style == "boundary" or "draw=capink," in style:
            for segment in re.findall(r"\(\w+\)(?:--\(\w+\))+(?:--cycle)?", path):
                names = re.findall(r"\((\w+)\)", segment)
                if segment.endswith("--cycle"):
                    names.append(names[0])
                outline.extend(zip(names, names[1:]))
    boundary = "a one b c three d e f g a".split()
    require(
        sorted(outline) == sorted(zip(boundary, boundary[1:])),
        "The solid boundary must trace the extreme sites in order",
    )
    larger = locate("fill", "(l)--(large)--(r)--cycle;", "added")
    hatching = locate("path", "(l)--(large)--(r)--cycle;", "hatch")
    smaller = locate("fill", "(l)--(small)--(r)--cycle;", "fill=cap")
    require(
        larger < hatching < smaller, "The smaller cap must mask the hatching inside it"
    )
    locate("draw", "(l)--(large)--(r)(l)--(small)--(r);")
    locate(
        "draw",
        "(normalbase)--(normalend);" if "normalbase" in c else "(m)--(normalend);",
    )
    if "raytip" in c:
        locate("draw", "(m)--(raytip);")
        locate("draw", "(m)--(large);")
    else:
        locate("draw", "(m)--(rayend);")
    for name in ["probe", "probezoom"]:
        require(
            re.search(r"\\node\[probe\]at\(" + name + r"\)\{\};", flat),
            f"The probe marker must be drawn at {name}",
        )


def check_dimensions(tex, detail, normal, small, large):
    number = r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)"
    pt = rf"\(\s*({number})\s*,\s*({number})\s*\)"
    lines = re.findall(rf"\\draw\[dim\]\s*{pt}\s*--\s*{pt}\s*;", tex)
    arrows = [((F(x), F(y)), (F(v), F(w))) for x, y, v, w in lines]
    require(
        any(sub(q, p) == detail or sub(p, q) == detail for p, q in arrows),
        "The edge-length arrow must have the same length and direction as the edge",
    )

    def measures_increment(p, q):
        return det(sub(q, p), normal) == 0 and {dot(p, normal), dot(q, normal)} == {
            dot(small, normal),
            dot(large, normal),
        }

    require(
        any(measures_increment(p, q) for p, q in arrows),
        "The height arrow must span the normal levels of the two apices",
    )


def check_probe_centre(tex, centre):
    number = r"[+-]?(?:\d+(?:\.\d*)?|\.\d+)"
    pt = rf"\(\s*({number})\s*,\s*({number})\s*\)"
    paths = re.findall(
        rf"\\draw\[[^;]+?\]\s*{pt}\s*--\s*{pt}\s*{pt}\s*--\s*{pt}\s*;", tex
    )
    for values in paths:
        a, b, c, d = [(F(values[i]), F(values[i + 1])) for i in range(0, 8, 2)]
        if (
            middle(a, b) == middle(c, d) == centre
            and a != b
            and c != d
            and dot(sub(a, b), sub(c, d)) == 0
        ):
            return
    raise ValueError(
        "The centre cross must be drawn at the centre of the upper rectangle"
    )


def validate_caps(source=None):
    source = (
        Path(source)
        if source is not None
        else Path(__file__).with_name("hull_caps.tex")
    )
    tex, c = read_geometry(source)
    check_painted_regions(tex, c)

    def points(names):
        return [c[name] for name in names.split()]

    core = points("a b c d e f g")
    candidates = points("one two three four")
    probe = c["probe"]
    require(
        same_cycle(convex_hull(core), core),
        "The listed fixed vertices must be strictly extreme",
    )
    require(
        c["origin"] == middle(c["a"], c["f"]) == middle(c["e"], c["g"]),
        "The probe centre must be the centre of the upper rectangle",
    )
    check_probe_centre(tex, c["origin"])
    signs = [turn(core[i], core[i + 1], x) for i, x in enumerate(candidates)]
    open_edges = [i + 1 for i, h in enumerate(signs) if h < 0]
    require(all(signs) and open_edges == [1, 3], "Only edges 1 and 3 must open")
    require(
        all(strictly_inside(x, core) for x in points("two four")),
        "Closed candidates must be internal",
    )
    left, right = points("a one b"), points("c three d")
    require(
        max(p[0] for p in left) < min(p[0] for p in right),
        "The displayed caps must be disjoint",
    )
    require(
        strictly_inside(probe, left) and turn(c["a"], c["b"], probe) < 0,
        "The realized probe must lie strictly inside cap 1 and outside the core",
    )
    full = points("a one b c three d e f g")
    require(
        strictly_inside(probe, full),
        "The realized probe must be strictly inside the enlarged hull",
    )
    require(
        same_cycle(convex_hull(core + candidates + [probe]), full),
        "The hull of all actual sites must have the drawn cyclic boundary",
    )
    require(
        twice_area(full) == twice_area(core) + twice_area(left) + twice_area(right),
        "The areas of both external caps must account for the hull enlargement",
    )

    l, r, m, small, large = points("l r m small large")
    edge, detail = sub(c["b"], c["a"]), sub(r, l)
    edge_norm2 = dot(edge, edge)

    def zoom(p):
        v = sub(p, c["a"])
        x, y = dot(v, edge) / edge_norm2, det(edge, v) / edge_norm2
        return (
            l[0] + x * detail[0] - y * detail[1],
            l[1] + x * detail[1] + y * detail[0],
        )

    require(
        m == middle(l, r) == zoom(middle(c["a"], c["b"])),
        "The midpoint must match in the two views",
    )
    require(
        zoom(c["one"]) == small,
        "The smaller cap must be an exact rotated enlargement of cap 1",
    )
    require(
        zoom(probe) == c["probezoom"]
        and strictly_inside(c["probezoom"], [l, small, r]),
        "The second probe mark must show the very same realization",
    )
    normal_start = c.get("normalbase", m)
    require(
        turn(l, r, normal_start) == 0
        and dot(sub(normal_start, l), sub(normal_start, r)) <= 0,
        "The outward normal must start on the illustrated edge",
    )
    normal = sub(c["normalend"], normal_start)
    v, v2 = (sub(c[key], m) for key in ("small", "large"))
    ray = sub(c["raytip"] if "raytip" in c else c["rayend"], m)
    require(
        dot(detail, normal) == 0 and det(detail, normal) < 0,
        "The marked normal must point outward",
    )
    check_dimensions(tex, detail, normal, small, large)
    require(
        det(v, v2) == det(v, ray) == 0
        and dot(v, ray) > 0
        and dot(v, v2) > dot(v, v) > 0,
        "Both apices must lie in strictly increasing order on the marked ray",
    )
    require(
        strictly_inside(small, [l, large, r]),
        "The smaller apex must be inside the larger cap",
    )
    unit_length = norm(normal)
    h1, h2 = dot(v, normal) / unit_length, dot(v2, normal) / unit_length
    require(0 < h1 < h2, "Both apices must have positive, increasing normal height")
    area1, area2 = twice_area([l, small, r]) / 2, twice_area([l, large, r]) / 2
    extra = (twice_area([l, small, large]) + twice_area([r, small, large])) / 2
    require(
        area2 - area1 == extra == norm(detail) * (h2 - h1) / 2 > 0,
        "Area added must equal one half of the base times the normal height increment",
    )
    require(
        norm(detail) ** 2 * twice_area(left) == norm(edge) ** 2 * 2 * area1,
        "The first cap area must obey the square of the zoom factor",
    )
    return {
        "figure_source_sha256": sha256(source.read_bytes()).hexdigest(),
        "open_edge_indices": open_edges,
        "weights_of_open_edges_in_score_example": [
            (2, 3, 4, 5)[i - 1] for i in open_edges
        ],
        "ordered_extreme_labels": "a X1 b c X3 d e f g".split(),
        "probe_in_first_cap_and_internal_to_full_hull": True,
        "proper_similarity_scale": str(norm(detail) / norm(edge)),
        "second_to_first_apex_scale": str(h2 / h1),
        "detail_heights_in_picture_units": [str(h1), str(h2)],
        "detail_cap_areas_in_square_picture_units": [str(area1), str(area2)],
        "detail_added_area_in_square_picture_units": str(extra),
        "scope": "Exact rational checks of the drawn instance. Gaussian mass is the integral of the probe density over the added region. Averaging that mass over outward draws gives the change in conditional capture. No numerical Gaussian calibration is asserted by this illustration.",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--source",
        type=Path,
        help="TikZ file, default hull_caps.tex next to this script",
    )
    args = parser.parse_args()
    print(json.dumps(validate_caps(args.source), indent=2))
