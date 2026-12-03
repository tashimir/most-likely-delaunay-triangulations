# In "How misleading can the centres be?", certify the geometry and probability bounds for the four-centre Delaunay example.
from fractions import Fraction as F
from math import comb, factorial, isqrt
import itertools
import json


def atan_interval(x, n=32):
    total = sum(((-1) ** k * x ** (2 * k + 1) / F(2 * k + 1) for k in range(n)), F(0))
    term = (-1) ** n * x ** (2 * n + 1) / F(2 * n + 1)
    return (min(total, total + term), max(total, total + term))


def radical_upper(x, digits=18):
    scale = 10**digits
    q = isqrt(x.numerator * scale * scale // x.denominator)
    return F(q + 1, scale)


def determinant(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum(
        (
            (-1) ** j * rows[0][j] * determinant([r[:j] + r[j + 1 :] for r in rows[1:]])
            for j in range(len(rows))
        ),
        F(0),
    )


def geometry(points, faces):
    orientations = {
        "".join(("ABCD"[i] for i in tri)): determinant(
            [[*points[i], F(1)] for i in tri]
        )
        for tri in itertools.combinations(range(4), 3)
    }
    incircle = determinant([[x, y, x * x + y * y, F(1)] for x, y in points])
    if not (all(orientations.values()) and incircle):
        raise ValueError("A finite geometric or numerical check failed.")
    for face in faces:
        rem = next((i for i in range(4) if i not in face))
        det = determinant(
            [[*points[i], sum((z * z for z in points[i])), F(1)] for i in [*face, rem]]
        )
        orient = determinant([[*points[i], F(1)] for i in face])
        if not det * orient < 0:
            raise ValueError("A finite geometric or numerical check failed.")
    return {
        "orientations": {k: str(v) for k, v in orientations.items()},
        "incircle_ABCD": str(incircle),
        "faces": faces,
        "empty_circle_checks": len(faces),
        "generic": True,
    }


def certificate():
    a, b = atan_interval(F(1, 5))
    c, d = atan_interval(F(1, 239))
    pi_lo, pi_hi = (16 * a - 4 * d, 16 * b - 4 * c)
    n = 24
    x = F(1, 3)
    asin_lo = sum(
        (F(comb(2 * k, k), 4**k * (2 * k + 1)) * x ** (2 * k + 1) for k in range(n)),
        F(0),
    )
    first = F(comb(2 * n, n), 4**n * (2 * n + 1)) * x ** (2 * n + 1)
    asin_hi = asin_lo + first / (1 - x * x)
    q_lo, q_hi = (asin_lo / pi_hi, asin_hi / pi_lo)
    r_lo, r_hi = ((1 - 6 * q_hi) / 4, (1 - 6 * q_lo) / 4)
    t = F(19, 1600)
    n = 12
    cosh_lo = sum((t ** (2 * k) / F(factorial(2 * k)) for k in range(1, n + 1)), F(0))
    first = t ** (2 * n + 2) / F(factorial(2 * n + 2))
    ratio = t * t / F((2 * n + 3) * (2 * n + 4))
    epsilon = radical_upper(cosh_lo + first / (1 - ratio)) / 2
    convex = (q_lo - epsilon, q_hi + epsilon)
    interior = (r_lo - epsilon, r_hi + epsilon)
    display_interior = (F(835, 10000), F(920, 10000))
    display_convex = (F(1039, 10000), F(1124, 10000))
    if not display_interior[0] < interior[0] < interior[1] < display_interior[1]:
        raise ValueError("A finite geometric or numerical check failed.")
    if not display_convex[0] < convex[0] < convex[1] < display_convex[1]:
        raise ValueError("A finite geometric or numerical check failed.")
    if not display_interior[1] < display_convex[0]:
        raise ValueError("A finite geometric or numerical check failed.")
    centres = [[-1, -1], [1, -1], [0, 1], [0, 0]]
    representative = [[-1, -1], [1, -1], [1, 1], [-1, F(3, 2)]]
    g0 = geometry(
        [[F(z) for z in p] for p in centres], [[0, 1, 3], [0, 2, 3], [1, 2, 3]]
    )
    g1 = geometry([[F(z) for z in p] for p in representative], [[0, 1, 2], [0, 2, 3]])
    interval = lambda v: {
        "lower_rational": str(v[0]),
        "upper_rational": str(v[1]),
        "lower_float_for_display": float(v[0]),
        "upper_float_for_display": float(v[1]),
    }
    return {
        "centres": centres,
        "sigma": 20,
        "centre_type": g0,
        "convex_representative": [[float(z) for z in p] for p in representative],
        "convex_type": g1,
        "lambda_squared": str(t),
        "epsilon_upper": str(epsilon),
        "central_convex_type": interval((q_lo, q_hi)),
        "central_interior_type": interval((r_lo, r_hi)),
        "convex_probability": interval(convex),
        "centre_probability": interval(interior),
        "display_centre": interval(display_interior),
        "display_convex": interval(display_convex),
        "strict_gap_lower": str(convex[0] - interior[1]),
        "method": "Gaussian inversion symmetry, mixture chi-square and total variation",
        "rounding": "All certificate inequalities use exact rational arithmetic; floats are display-only.",
        "sampling": "None. These are deterministic probability enclosures.",
        "series_terms": {"atan": 32, "asin": 24, "cosh_minus_one": 12},
    }


if __name__ == "__main__":
    print(json.dumps(certificate(), indent=2))
