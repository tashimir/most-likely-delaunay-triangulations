# In "The most probable convex hull", check rational labelled hulls, triangle areas and interval bounds for the ideal subset score.
from fractions import Fraction as F
from itertools import product
from math import prod
from pathlib import Path
import json


def orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def chain(points):
    edges = []
    for p in points:
        while len(edges) >= 2 and orient(edges[-2], edges[-1], p) <= 0:
            edges.pop()
        edges.append(p)
    return edges


def hull(points):
    order = sorted(points)
    return chain(order)[:-1] + chain(reversed(order))[:-1]


def doubled_area(vertices):
    return abs(
        sum(
            p[0] * q[1] - p[1] * q[0]
            for p, q in zip(vertices, vertices[1:] + vertices[:1])
        )
    )


def geometry(m, horizontal):
    anchors = [(F(horizontal * j), F(20 * j * (j - m)), f"A{j}") for j in range(m + 1)]
    half = [
        ((a[0] + b[0]) / 2, (a[1] + b[1]) / 2) for a, b in zip(anchors, anchors[1:])
    ]
    step = F(1, 64)
    upper = [(F(horizontal * m), F(20 * m * m), "UR"), (F(0), F(20 * m * m), "UL")]
    center = (F(horizontal * m, 2), F(10 * m * m), "P")
    area = doubled_area(hull(anchors + upper))
    checks = 0
    for choices in product((False, True), repeat=m):
        optional = [
            (x, y - step if bit else y + step, f"O{i}")
            for i, ((x, y), bit) in enumerate(zip(half, choices))
        ]
        sites = anchors + upper + optional
        target = []
        for i, a in enumerate(anchors):
            target.append(a[2])
            if i < m and choices[i]:
                target.append(f"O{i}")
        target.extend(p[2] for p in upper)
        actual = hull(sites)
        assert [p[2] for p in actual] == target
        assert doubled_area(actual) == area + horizontal * step * sum(choices)
        assert [p[2] for p in hull(sites + [center])] == target
        for (x, y), bit in zip(half, choices):
            ear_point = (x, y - step / 3, "P")
            with_probe = [p[2] for p in hull(sites + [ear_point])]
            assert ("P" not in with_probe) == bit
            if bit:
                assert with_probe == target
            checks += 1
    return dict(
        edges=m,
        base_dx=horizontal,
        masks=2**m,
        central_probe_tests=2**m,
        ear_probe_tests=checks,
        exact_area_and_order_tests=2**m,
    )


def exp_bounds(x):
    assert 0 <= x < 1
    term, total = F(1), F(1)
    for j in range(1, 25):
        term *= -x / j
        total += term
    return total - x * term / 25, total


def decimal_enclosure(lo, hi, places=16):
    scale = 10**places
    low_num = (lo.numerator * scale) // lo.denominator
    high_num = -((-hi.numerator * scale) // hi.denominator)

    def fixed(i):
        prefix = "-" if i < 0 else ""
        a, b = divmod(abs(i), scale)
        return f"{prefix}{a}.{b:0{places}d}"

    return [fixed(low_num), fixed(high_num)]


def ideal(weights, target):
    b, alpha = F(7, 8), F(1, 1000)
    rate = alpha / (b + alpha * target)
    odds = [exp_bounds(rate * a) for a in weights]
    zlo = prod(1 + lo for lo, _ in odds)
    zhi = prod(1 + hi for _, hi in odds)

    def probability(x):
        lo, hi = exp_bounds(rate * x)
        return ((b + alpha * x) * lo / zhi, (b + alpha * x) * hi / zlo)

    feasible = {}
    for choice in product((0, 1), repeat=len(weights)):
        x = sum(a * c for a, c in zip(weights, choice))
        feasible.setdefault(x, []).append([i + 1 for i, c in enumerate(choice) if c])
    ranges = {x: probability(x) for x in feasible}
    best = max(ranges, key=lambda x: ranges[x][0])
    next_lo = max(lo for x, (lo, _) in ranges.items() if x != best)
    next_hi = max(hi for x, (_, hi) in ranges.items() if x != best)
    gap_lo, gap_hi = ranges[best][0] - next_hi, ranges[best][1] - next_lo
    assert gap_lo > 0
    assert all(sum(weights[i - 1] for i in group) == best for group in feasible[best])
    if target in feasible:
        assert target == best and gap_lo > F(1, 64 * (2 ** len(weights))) * alpha**2
    return dict(
        weights=weights,
        target=target,
        B=str(b),
        alpha=str(alpha),
        subset_sum_feasible=target in feasible,
        maximizing_total=best,
        maximizing_subsets_labelled_from_one=feasible[best],
        best_probability_interval=decimal_enclosure(*ranges[best]),
        gap_to_best_other_total_interval=decimal_enclosure(gap_lo, gap_hi),
    )


if __name__ == "__main__":
    geo = [geometry(m, dx) for dx in (1, 20) for m in range(2, 8)]
    out = dict(
        scope="Finite checks of labelled hull signatures, ear areas and probe membership for rational fixed configurations, and separate exact enclosures for the ideal score. Gaussian calibration, positive-variance anchor transfer and polynomial bounds are analytical, and were not simulated here.",
        base="Anchor A_j=(dx*j,20*j*(j-m)), j=0,...,m, plus top anchors (0,20m^2) and (m*dx,20m^2). Probe center (dx*m/2,10m^2); optional midpoint displaced vertically by -1/64 if selected, +1/64 otherwise. The interior of each candidate outer ear is tested at its centroid.",
        geometry=geo,
        total_masks=sum(row["masks"] for row in geo),
        total_ear_probe_tests=sum(row["ear_probe_tests"] for row in geo),
        probability_method="Alternating Taylor bounds at degrees 24 and 25 for exp(-x), x in [0,1). The interval for each score includes the common orientation-probability normalization.",
        subset_sum=[ideal([2, 3, 4, 5], 7), ideal([2, 3, 4, 5], 13)],
    )
    assert out["subset_sum"][0]["maximizing_subsets_labelled_from_one"] == [
        [2, 3],
        [1, 4],
    ]
    assert out["subset_sum"][1]["maximizing_total"] == 14
    print(json.dumps(out, indent=2))
