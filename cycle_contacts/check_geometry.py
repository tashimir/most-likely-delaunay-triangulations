# In "Linearizing the diagonal test and coupling cycles", check the exact bridge coordinates, contact derivatives and phase advantage used in the figures.
from fractions import Fraction as F
from itertools import combinations, permutations
import json

t = F(1, 10)
A = (F(0), F(1))
B = (F(-1), F(0))
C = (F(1), F(0))
D = (2 * t / (1 + t * t), (1 - t * t) / (1 + t * t))


def det(rows):
    total = F(0)
    for perm in permutations(range(4)):
        term = F(
            (-1) ** sum((perm[i] > perm[j] for i in range(4) for j in range(i + 1, 4)))
        )
        for i, j in enumerate(perm):
            term *= rows[i][j]
        total += term
    return total


def incircle(points):
    return det([[p[0], p[1], p[0] ** 2 + p[1] ** 2, 1] for p in points])


def derivative(points, index, vector):
    rows = [[p[0], p[1], p[0] ** 2 + p[1] ** 2, 1] for p in points]
    p = points[index]
    rows[index] = [vector[0], vector[1], 2 * (p[0] * vector[0] + p[1] * vector[1]), 0]
    return det(rows)


derivatives = {}
normalizer = -derivative([A, B, C, D], 3, D)
for name, index, vector in [("a", 0, A), ("b", 1, (1, 0)), ("minus_c", 2, (-1, 0))]:
    derivatives[name] = derivative([A, B, C, D], index, vector) / normalizer
assert derivatives["a"] == (1 - t * t) / (1 + t * t)
assert derivatives["b"] == t * (1 - t) / (1 + t * t)
assert derivatives["minus_c"] == -t * (1 + t) / (1 + t * t)
for p in [A, B, C, D]:
    assert p[0] ** 2 + p[1] ** 2 == 1
assert incircle([A, B, C, D]) == 0
circles = [(-2, 0), (0, 0), (2, 0)]
cells = [
    [(F(-3), 0), (-2, 1), (-1, 0), (F(-2) - F(12, 13), -F(5, 13))],
    [(-1, 0), (0, 1), (F(20, 101), F(99, 101)), (1, 0)],
    [(1, 0), (2, -1), (3, 0), (F(2) + F(12, 13), F(5, 13))],
]
for (cx, cy), pts in zip(circles, cells):
    for px, py in pts:
        assert (px - cx) ** 2 + (py - cy) ** 2 == 1
        for ox, oy in circles:
            assert (px - ox) ** 2 + (py - oy) ** 2 >= 1
q = [(-3, 0), (-2, 1), (-1, 0), (-2 - F(12, 13), -F(5, 13))]
r = [(3, 0), (2, -1), (1, 0), (2 + F(12, 13), F(5, 13))]
q_contact = derivative(q, 2, (1, 0)) / -derivative(q, 3, (-F(12, 13), -F(5, 13)))
r_contact = derivative(r, 2, (-1, 0)) / -derivative(r, 3, (F(12, 13), F(5, 13)))
assert q_contact == r_contact == F(3, 13)
allcenters = [
    (x + ox, y + oy)
    for ox, oy in [(0, 0), (8, 4)]
    for x, y in [(0, 0), (2, 0), (4, 0), (4, 2), (4, 4), (2, 4), (0, 4), (0, 2)]
] + [(6, 4)]
assert (
    min(
        (
            (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2
            for a, b in combinations(allcenters, 2)
        )
    )
    == 4
)
bridge_touches = [p for p in allcenters[:-1] if (p[0] - 6) ** 2 + (p[1] - 4) ** 2 == 4]
assert bridge_touches == [(4, 4), (8, 4)]
phase_checks = []
for wb, wc in [(F(3, 5), F(7, 8)), (F(5, 4), F(1, 3)), (F(1), F(1))]:
    equal = max((y * (wb - wc) for y in [-1, 1]))
    opposite = max((y * (wb + wc) for y in [-1, 1]))
    assert opposite - equal == 2 * min(wb, wc)
    phase_checks.append(
        {"w_B": str(wb), "w_C": str(wc), "advantage": str(opposite - equal)}
    )
result = {
    "bridge_D": [str(v) for v in D],
    "normalizer": str(normalizer),
    "derivatives": {k: str(v) for k, v in derivatives.items()},
    "cycle_contact_derivatives": {"q": str(q_contact), "r": str(r_contact)},
    "unit_circles_and_no_interior_conflicts": True,
    "encoding_bridge_touches": bridge_touches,
    "phase_examples": phase_checks,
    "scope": "Exact finite checks of the objects in these illustrations, not proof of the general geometric construction.",
}
print(json.dumps(result, indent=2))
