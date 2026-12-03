# In "Encoding an independent set in Delaunay diagonals", check exact local identities used in the bridge construction.
from fractions import Fraction as F
from itertools import permutations, product
import json


def det(rows):
    total = F(0)
    for p in permutations(range(len(rows))):
        parity = sum((p[i] > p[j] for i in range(len(p)) for j in range(i + 1, len(p))))
        term = F((-1) ** parity)
        for i, j in enumerate(p):
            term *= rows[i][j]
        total += term
    return total


def incircle(points):
    return det([[x, y, x * x + y * y, F(1)] for x, y in points])


cofactors = []
for t in (F(1, 8), F(1, 16), F(1, 100)):
    a, b, c = (
        (1 - t * t) / (1 + t * t),
        t * (1 - t) / (1 + t * t),
        t * (1 + t) / (1 + t * t),
    )
    points = [(F(1), F(0)), (F(0), F(1)), (F(0), F(-1)), (a, -2 * t / (1 + t * t))]
    orientation = det([[x, y, F(1)] for x, y in points[:3]])
    iota = 1 if orientation > 0 else -1
    assert all(
        (sum((k * p[d] for k, p in zip((a, -b, c, -1), points))) == 0 for d in (0, 1))
    )
    assert a - b + c - 1 == 0
    derivatives = []
    for index, normal, expected in (
        (0, points[0], a),
        (1, (F(0), F(-1)), b),
        (2, (F(0), F(1)), -c),
        (3, points[3], F(-1)),
    ):

        def value(h):
            displaced = list(points)
            displaced[index] = tuple((points[index][d] + h * normal[d] for d in (0, 1)))
            return iota * incircle(displaced) / 4

        derivative = (-value(2) + 8 * value(1) - 8 * value(-1) + value(-2)) / 12
        assert derivative == expected, (t, index, derivative, expected)
        derivatives.append(str(derivative))
    cofactors.append({"t_prime": str(t), "derivatives_U_VB_VC_Q": derivatives})


def perimeter(x0, x1, y0, y1):
    return {
        (x, y)
        for x in range(x0, x1 + 1)
        for y in range(y0, y1 + 1)
        if x in (x0, x1) or y in (y0, y1)
    }


lower = perimeter(-20, 0, -40, 0)
upper = perimeter(0, 20, 2, 40)
bridge = (0, 1)
distance2 = lambda p, q: sum(((p[i] - q[i]) ** 2 for i in (0, 1)))
assert not any((distance2(p, q) == 1 for p in lower for q in upper))
bridge_neighbors = sorted((p for p in lower | upper if distance2(p, bridge) == 1))
assert bridge_neighbors == [(0, 0), (0, 2)]
assert all(
    (
        sum((distance2(p, q) == 1 for q in side)) == 2
        for side in (lower, upper)
        for p in side
    )
)
values = (-4, -1, 0, 1, 4)
weights = (F(1, 10), F(1, 5), F(2, 5), F(1, 5), F(1, 10))
cdf = lambda x: min(F(1), max(F(0), F(1, 2) + x / 4))
fq = [cdf(F(1, 3) + F(v, 2)) for v in values]
fr = [cdf(-F(1, 5) + F(2 * v, 3)) for v in values]
fx = [[cdf(F(1, 7) + F(v, 5) - F(w, 3)) for w in values] for v in values]
mean = lambda xs: sum((w * x for w, x in zip(weights, xs)))
bq, br = (mean(fq), mean(fr))
fx_b = [mean(row) for row in fx]
fx_c = [mean([fx[i][j] for i in range(5)]) for j in range(5)]
bx = mean(fx_b)
kb = mean([(fq[i] - bq) * (fx_b[i] - bx) for i in range(5)])
kc = mean([(fr[j] - br) * (fx_c[j] - bx) for j in range(5)])
k3 = sum(
    (
        weights[i]
        * weights[j]
        * (fq[i] - bq)
        * (fr[j] - br)
        * (fx[i][j] - fx_b[i] - fx_c[j] + bx)
        for i in range(5)
        for j in range(5)
    )
)
lhs = sum(
    (
        weights[i] * weights[j] * fq[i] * fr[j] * fx[i][j]
        for i in range(5)
        for j in range(5)
    )
)
rhs = bq * bx * br + kb * br + kc * bq + k3
assert lhs == rhs
assert k3 != 0
edges = [(i, j) for i in range(4) for j in range(i + 1, 4)]
score_cases = []
for wb, wc in ((F(1), F(6, 5)), (F(2, 3), F(1)), (F(1), F(3))):
    w = min(wb, wc)
    for ratio in (F(7, 5), F(2), F(13, 5)):
        field = ratio * w
        alpha = F(3, 2) - field / (2 * w)
        scores = []
        for z in product((-1, 1), repeat=4):
            direct = max(
                (
                    sum((y * (wb * z[u] - wc * z[v]) for y, (u, v) in zip(ys, edges)))
                    - field * sum(z)
                    for ys in product((-1, 1), repeat=6)
                )
            )
            selected = [i for i in range(4) if z[i] == 1]
            inside = sum((z[u] == z[v] == 1 for u, v in edges))
            formula = (
                6 * abs(wb - wc) + 4 * field + 4 * w * (alpha * len(selected) - inside)
            )
            assert direct == formula
            scores.append((direct, len(selected)))
        maximum = max((score for score, _ in scores))
        assert all((size == 1 for score, size in scores if score == maximum))
        score_cases.append(
            {
                "w_B": str(wb),
                "w_C": str(wc),
                "field_over_W": str(ratio),
                "alpha": str(alpha),
                "optimal_set_size": 1,
            }
        )
receipt = {
    "scope": "Exact finite checks of geometric coefficients, a bridge, the three-factor identity and the independent-set score.",
    "cofactor_checks": cofactors,
    "bridge_neighbors": bridge_neighbors,
    "triple_identity": {"left": str(lhs), "right": str(rhs), "third_term": str(k3)},
    "score_checks": score_cases,
}
print(json.dumps(receipt, indent=2))
