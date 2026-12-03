# In "Encoding an independent set in Delaunay diagonals", check positions, diagonals and signed radial coefficients in the shared-site drawing.
import json
import math
import re
import sys
from fractions import Fraction
from pathlib import Path


def coordinates(line):
    return [
        tuple(map(float, match))
        for match in re.findall(r"\(([-\d.]+),([-\d.]+)\)", line)
    ]


def disk(line):
    return coordinates(line)[0], float(re.search(r"radius=([\d.]+)mm", line)[1])


def segment(line):
    start, end = coordinates(line)
    return start, end


def difference(start, end):
    return tuple(a - b for a, b in zip(start, end))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def close(a, b, tol=2e-5):
    return math.dist(a, b) < tol


def verify(tex):
    lines = tex.read_text("utf8").splitlines()
    disks = [
        disk(line) for line in lines if re.match(r"\\path\[(cell|bridge)(?:,|\])", line)
    ]
    hulls = [coordinates(line) for line in lines if line.startswith(r"\path[hull")]
    arrow_lines = [line for line in lines if line.startswith(r"\draw[movement]")]
    centers, radii = zip(*disks[:3])
    assert len(hulls) == 3 and len(disks) == 9 and len(arrow_lines) == 3
    angle_t = []
    ratios = []
    for index, (points, center, radius) in enumerate(zip(hulls, centers, radii)):
        assert len(points) == 4
        a, b, c, d = [difference(p, center) for p in points]
        assert all(abs(math.hypot(*p) - radius) < 2e-5 for p in (a, b, c))
        t = abs(a[0] * d[1] - a[1] * d[0]) / (
            math.hypot(*a) * math.hypot(*d) + dot(a, d)
        )
        assert abs(t - 0.2) < 2e-5, (index, t)
        angle_t.append(t)
        ratios.append(math.hypot(*d) / radius)
    assert abs(ratios[0] - 1) < 2e-5 and ratios[1] < 1 < ratios[2]
    (blue,) = [
        segment(line)
        for line in lines
        if line.startswith(r"\draw[draw=diagblue")
        and "Stealth" not in line
        and len(coordinates(line)) == 2
    ]
    (orange,) = [
        segment(line)
        for line in lines
        if line.startswith(r"\draw[draw=diagorange")
        and "Stealth" not in line
        and len(coordinates(line)) == 2
    ]
    for segment_points, intended in [
        (blue, (hulls[1][1], hulls[1][3])),
        (orange, (hulls[2][0], hulls[2][2])),
    ]:
        assert all(
            any(close(p, q) for q in intended) for p in segment_points
        ) and not close(*segment_points)

    t = Fraction(1, 5)
    a, b, c = (
        (1 - t * t) / (1 + t * t),
        t * (1 - t) / (1 + t * t),
        t * (1 + t) / (1 + t * t),
    )
    zooms = [
        line
        for line in lines
        if line.startswith(r"\draw[draw=black") and "Stealth" in line
    ]
    assert len(zooms) == 2
    rings = [
        coordinates(line)[0]
        for line in lines
        if line.startswith(r"\path[marker") and coordinates(line)
    ]
    points_drawn = [
        coordinates(line)[0]
        for line in lines
        if line.startswith(r"\path[fill=black]") and coordinates(line)
    ]
    zoom_factors = []
    for points, center, radius, zoom in zip(
        hulls[1:], centers[1:], radii[1:], zooms, strict=True
    ):
        ray = difference(points[3], center)
        norm = math.hypot(*ray)
        expected_start = tuple(c + r * radius / norm for c, r in zip(center, ray))
        assert sum(close(mark, expected_start) for mark in rings) == 1
        zoom_start, zoom_tip = segment(zoom)
        assert sum(close(mark, zoom_start) for mark in rings) == 1
        delta = difference(points[3], expected_start)
        expected_end = tuple(z + 5 * d for z, d in zip(zoom_start, delta))
        assert (
            sum(close(dot_site, expected_end, 1e-4) for dot_site in points_drawn) == 1
        )
        actual_end = min(points_drawn, key=lambda p: math.dist(p, expected_end))
        zoom_vector = difference(zoom_tip, zoom_start)
        assert (
            dot(zoom_vector, delta) > 0
            and abs(zoom_vector[0] * delta[1] - zoom_vector[1] * delta[0]) < 1e-4
        )
        assert 0 < math.dist(zoom_tip, actual_end) < 1.1
        zoom_factors.append(math.dist(zoom_start, actual_end) / math.hypot(*delta))

    glyphs = [
        line
        for line in lines
        if (
            line.startswith(r"\draw[draw=risegreen")
            or line.startswith(r"\draw[draw=fallpurple")
        )
        and "Stealth" in line
        and len(coordinates(line)) == 2
    ]
    assert len(glyphs) == 6
    contacts = []
    expected = [[1, 1], [1, 1], [-1, 1]]
    for i, (weights, code, role) in enumerate(
        zip(
            [(a, -b), (c, -b), (c, c)],
            expected,
            ["cycle", "lower bridge", "upper bridge"],
        )
    ):
        (left, rl), (right, rr) = disks[3 + 2 * i : 5 + 2 * i]
        site, tip = segment(arrow_lines[i])
        assert abs(math.dist(left, right) - (rl + rr)) < 2e-5
        assert (
            abs(math.dist(site, left) - rl) < 2e-5
            and abs(math.dist(site, right) - rr) < 2e-5
        )
        displacement = difference(tip, site)
        normals = [difference(site, x) for x in (left, right)]
        assert math.hypot(*displacement) > 0
        assert all(
            abs(normal[0] * displacement[1] - normal[1] * displacement[0]) < 2e-5
            for normal in normals
        )
        increments = [
            math.copysign(1, float(w) * dot(normal, displacement))
            for w, normal in zip(weights, normals)
        ]
        assert increments == code
        for k, (center, radius) in enumerate(((left, rl), (right, rr))):
            local = [
                line
                for line in glyphs
                if all(math.dist(p, center) < radius for p in segment(line))
            ]
            assert len(local) == 1, (role, k, local)
            (glyph,) = local
            start, end = segment(glyph)
            direction = math.copysign(1, end[1] - start[1])
            assert direction == increments[k] and abs(end[1] - start[1]) > 0.4
            correct_color = "risegreen" if direction > 0 else "fallpurple"
            assert "draw=" + correct_color in glyph
        contacts.append(
            {"contact": role, "effect_on_tests_from_left_to_right": increments}
        )
    units = [a * b * 169, c * b * 169, -c * c * 169]
    bars = [
        coordinates(line)
        for line in lines
        if line.startswith(r"\fill[") and "rectangle" in line
    ]
    zero_marks = [
        segment(line)
        for line in lines
        if line.startswith(r"\draw[draw=black")
        and "Stealth" not in line
        and len(coordinates(line)) == 2
        and abs(segment(line)[0][0] - segment(line)[1][0]) < 2e-5
    ]
    assert len(bars) == len(zero_marks) == 3
    scales = []
    for (left, right), (lower, upper), value in zip(
        bars, zero_marks, units, strict=True
    ):
        assert (
            lower[1] < left[1] < right[1] < upper[1] and abs(left[0] - lower[0]) < 2e-5
        )
        scale = (right[0] - left[0]) / value
        assert scale > 0
        scales.append(scale)
        numeric = f"{int(value):+d}"
        assert any(
            ("{$" + numeric + "$}") in line
            for line in lines
            if line.startswith(r"\node[")
        )
    assert max(scales) - min(scales) < 2e-5
    text = tex.read_text("utf8")
    assert (
        "$169$ times the covariance" in text
        and "$t=1/5$" in text
        and "$i$ at a corner" in text
    )
    return {
        "enlargement_factors": zoom_factors,
        "covariances_in_units_of_one_over_169": [int(x) for x in units],
        "bar_scale_mm_per_unit": scales,
        "angular_parameter": angle_t,
        "radial_positions_over_radius": ratios,
        "diagonals": ["BD", "AC"],
        "contacts": contacts,
        "corner_or_bridge_coefficients_at_t_one_fifth": [str(x) for x in (a, b, c)],
    }


if __name__ == "__main__":
    tex = (
        Path(sys.argv[1])
        if len(sys.argv) > 1
        else Path(__file__).resolve().parents[1] / "graphics" / "local_cells_gauss.tex"
    )
    print(json.dumps(verify(tex), indent=2))
