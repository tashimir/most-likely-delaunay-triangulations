# In "Encoding an independent set in Delaunay diagonals", verify the cycle triangulations and both bridge choices in the Gaussian construction.
import json
import math
import re
from pathlib import Path


def sub(p, q):
    return (p[0] - q[0], p[1] - q[1])


def norm(v):
    return math.hypot(v[0], v[1])


def dot(u, v):
    return u[0] * v[0] + u[1] * v[1]


def det(u, v):
    return u[0] * v[1] - u[1] * v[0]


def verify_bridge_choices(lines, cells, tol):
    coordinates = re.compile(r"\(([-\d.]+),([-\d.]+)\)")

    def points(line):
        return [tuple(map(float, match)) for match in coordinates.findall(line)]

    details = []
    for i, line in enumerate(lines[:-6]):
        if not line.startswith(r"\path[") or not lines[i + 1].startswith(
            r"\path[ndt edge,"
        ):
            continue
        radius = re.search(r"circle\[radius=([\d.]+)mm\]", line)
        if radius:
            (centre,) = points(line)
            dots = [points(lines[i + j])[0] for j in range(3, 7)]
            details.append(
                (
                    centre,
                    float(radius[1]),
                    points(lines[i + 1]),
                    dots,
                    points(lines[i + 2]),
                    lines[i + 2],
                )
            )

    assert len(details) == 6, f"Expected two bridge triples, found {len(details)} cells"
    assert min(d[0][1] for d in details[:3]) > max(d[0][1] for d in details[3:])
    originals = [cells[i] for i in (4, 16, 8)]
    old, _, last = [c[1] for c in originals]
    axis = sub(last, old)
    length_squared = dot(axis, axis)
    contrasts = []
    diagonals = []
    for start, signs in [(0, (1, 1, -1)), (3, (-1, -1, -1))]:
        row = details[start : start + 3]
        u, bridge, v = [d[0] for d in row]
        assert u[0] < bridge[0] < v[0]
        target_axis = sub(v, u)
        a = dot(axis, target_axis) / length_squared
        b = det(axis, target_axis) / length_squared
        scale = math.hypot(a, b)

        def project(point):
            x, y = sub(point, old)
            return (u[0] + a * x - b * y, u[1] + b * x + a * y)

        for original, detail, sign in zip(originals, row, signs):
            centre, radius, quad, sites, diagonal, style = detail
            assert abs(radius - scale) < tol * radius
            assert norm(sub(centre, project(original[1]))) < tol * radius
            for point, reference in zip(sites, original[5]):
                assert norm(sub(point, project(reference))) < tol * radius
            assert len(quad) == 4 and len(set(quad)) == 4
            assert all(min(norm(sub(p, q)) for q in sites) < tol * radius for p in quad)
            turns = [
                det(
                    sub(quad[(i + 1) % 4], quad[i]),
                    sub(quad[(i + 2) % 4], quad[(i + 1) % 4]),
                )
                for i in range(4)
            ]
            assert all(t > 0 for t in turns) or all(t < 0 for t in turns)
            a_site, b_site, c_site, d_site = sites
            expected = (b_site, d_site) if sign == 1 else (a_site, c_site)
            assert len(diagonal) == 2 and len(set(diagonal)) == 2
            assert all(
                min(norm(sub(p, q)) for q in expected) < tol * radius for p in diagonal
            )
            assert ("ndt selected" in style) == (sign == 1)
            assert ("[alt]" in style) == (sign == -1)
        contrasts.append(signs[1] * (signs[0] - signs[2]))
        diagonals.append(["BD" if sign > 0 else "AC" for sign in signs])
    assert contrasts == [2, 0]
    return {
        "cells_checked": len(details),
        "diagonals": diagonals,
        "leading_contrasts": contrasts,
    }


def verify(tex_path: Path, expected_t: float = 0.2, tol: float = 1e-5):
    lines = tex_path.read_text(encoding="utf8").splitlines()
    cells = []
    i = 0
    while i < len(lines):
        m = re.search(
            r"\\draw\[ndt construction\]\s*\(([^,]+),([^)]+)\)\s*circle\s*\(1\)",
            lines[i],
        )
        if m:
            O = (float(m.group(1)), float(m.group(2)))
            q_pts = [
                (float(x), float(y))
                for x, y in re.findall(r"\(([^,]+),([^)]+)\)", lines[i + 1])
            ]
            diag_pts = [
                (float(x), float(y))
                for x, y in re.findall(r"\(([^,]+),([^)]+)\)", lines[i + 2])
            ]
            is_orange = "ndtOrange" in lines[i + 2]
            dots = []
            for k in range(3, 7):
                dm = re.search(r"\(([^,]+),([^)]+)\)", lines[i + k])
                dots.append((float(dm.group(1)), float(dm.group(2))))
            cells.append((i + 1, O, q_pts, diag_pts, is_orange, dots))
            i += 7
        else:
            i += 1

    assert len(cells) == 17, f"Expected 17 cells, found {len(cells)}"
    records = []
    for idx, (lineno, O, q_pts, diag_pts, is_orange, dots) in enumerate(cells, 1):
        A, B, C, D = dots
        a, b, c, d = sub(A, O), sub(B, O), sub(C, O), sub(D, O)
        r_err = max(abs(norm(v) - 1.0) for v in (a, b, c, d))
        assert r_err < tol, f"Cell {idx} radius error {r_err}"
        t_val = abs(det(a, d)) / (norm(a) * norm(d) + dot(a, d))
        assert abs(t_val - expected_t) < tol, f"Cell {idx} t={t_val} != {expected_t}"
        assert len(q_pts) == 4
        turns = []
        for j in range(4):
            p0, p1, p2 = q_pts[j], q_pts[(j + 1) % 4], q_pts[(j + 2) % 4]
            turns.append(det(sub(p1, p0), sub(p2, p1)))
        assert all(tr > 0 for tr in turns) or all(
            tr < 0 for tr in turns
        ), f"Cell {idx} nonconvex"
        for qp in q_pts:
            assert min(norm(sub(qp, dp)) for dp in dots) < tol
        names = ["A", "B", "C", "D"]
        d_names = []
        for dp in diag_pts:
            j = min(range(4), key=lambda k: norm(sub(dp, dots[k])))
            assert norm(sub(dp, dots[j])) < tol
            d_names.append(names[j])
        diag = "".join(sorted(d_names))
        role = "bridge" if idx == 17 else ("Cu" if idx <= 8 else "Cv")
        expected_diag = "AC" if role == "Cv" else "BD"
        expected_sign = -1 if role == "Cv" else 1
        assert diag == expected_diag, f"Cell {idx} diag={diag} != {expected_diag}"
        assert (not is_orange) == (expected_sign == 1)
        records.append(
            {
                "cell": idx,
                "role": role,
                "line": lineno,
                "t": round(t_val, 8),
                "max_radius_err": round(r_err, 9),
                "sign": expected_sign,
                "diagonal": diag,
            }
        )

    bridge_A, bridge_B, bridge_C, bridge_D = cells[16][5]
    cu_contact = cells[4][5][2]
    cv_contact = cells[8][5][2]
    assert (
        norm(sub(bridge_B, cu_contact)) < tol
    ), "Bridge B does not match Cu cell 5 contact"
    assert (
        norm(sub(bridge_C, cv_contact)) < tol
    ), "Bridge C does not match Cv cell 9 contact"
    O_bridge = cells[16][1]
    touching = [
        idx
        for idx, c in enumerate(cells[:16], 1)
        if abs(norm(sub(c[1], O_bridge)) - 2.0) < 1e-4
    ]
    assert touching == [5, 9], f"Bridge touches {touching}, expected [5, 9]"
    for i1 in range(17):
        for i2 in range(i1 + 1, 17):
            dist = norm(sub(cells[i1][1], cells[i2][1]))
            assert dist >= 2.0 - 1e-4, f"Circles {i1+1} and {i2+1} overlap: dist={dist}"

    return {
        "bridge_comparison": verify_bridge_choices(lines, cells, tol),
        "file": str(tex_path.name),
        "cells_checked": 17,
        "expected_t": expected_t,
        "min_t": min(r["t"] for r in records),
        "max_t": max(r["t"] for r in records),
        "bridge_t": records[16]["t"],
        "bridge_D": list(bridge_D),
        "bridge_touching_cells": touching,
        "bridge_contacts_exact": True,
        "all_convex_and_diagonals_match_signs": True,
        "cells": records,
    }


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    tex = root / "graphics" / "graph_encoding_gauss.tex"
    if not tex.exists():
        import sys

        tex = Path(sys.argv[1])
    res = verify(tex)
    print(json.dumps(res, indent=2))
