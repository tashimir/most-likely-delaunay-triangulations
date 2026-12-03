# In "How misleading can the centres be?", verify the four-centre probability bounds using exact rational arithmetic.
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, isqrt
import json


def arctangent_bounds(x, terms=32):
    total = sum(
        ((-1) ** k * x ** (2 * k + 1) / (2 * k + 1) for k in range(terms)),
        Fraction(0),
    )
    next_term = (-1) ** terms * x ** (2 * terms + 1) / (2 * terms + 1)
    return min(total, total + next_term), max(total, total + next_term)


def square_root_upper(x):
    scale = 10**18
    integer = isqrt(x.numerator * scale * scale // x.denominator)
    return Fraction(integer + 1, scale)


def determinant(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum(
        (-1) ** j
        * rows[0][j]
        * determinant([row[:j] + row[j + 1 :] for row in rows[1:]])
        for j in range(len(rows))
    )


def verify():
    centres = [(-1, -1), (1, -1), (0, 1), (0, 0)]
    turns = [
        determinant([[*centres[i], 1] for i in triple])
        for triple in combinations(range(4), 3)
    ]
    incircle = determinant([[x, y, x * x + y * y, 1] for x, y in centres])
    if turns != [4, 2, -1, 1] or incircle != 6:
        raise ValueError("The centre geometry does not match the stated example.")

    atan5_lower, atan5_upper = arctangent_bounds(Fraction(1, 5))
    atan239_lower, atan239_upper = arctangent_bounds(Fraction(1, 239))
    pi_lower = 16 * atan5_lower - 4 * atan239_upper
    pi_upper = 16 * atan5_upper - 4 * atan239_lower
    x = Fraction(1, 3)
    terms = 24
    arcsine_lower = sum(
        (
            Fraction(comb(2 * k, k), 4**k * (2 * k + 1)) * x ** (2 * k + 1)
            for k in range(terms)
        ),
        Fraction(0),
    )
    next_term = Fraction(comb(2 * terms, terms), 4**terms * (2 * terms + 1))
    next_term *= x ** (2 * terms + 1)
    arcsine_upper = arcsine_lower + next_term / (1 - x * x)
    q_lower, q_upper = arcsine_lower / pi_upper, arcsine_upper / pi_lower
    r_lower = (1 - 6 * q_upper) / 4
    r_upper = (1 - 6 * q_lower) / 4

    centroid = [sum(Fraction(point[j]) for point in centres) / 4 for j in range(2)]
    a = sum(
        (Fraction(point[j]) - centroid[j]) ** 2 / 400
        for point in centres
        for j in range(2)
    )
    if a != Fraction(19, 1600):
        raise ValueError("The normalized displacement differs from the stated value.")
    terms = 12
    cosh_lower = sum(a ** (2 * k) / factorial(2 * k) for k in range(1, terms + 1))
    next_term = a ** (2 * terms + 2) / factorial(2 * terms + 2)
    ratio = a * a / ((2 * terms + 3) * (2 * terms + 4))
    eta_upper = square_root_upper(cosh_lower + next_term / (1 - ratio)) / 2
    convex = q_lower - eta_upper, q_upper + eta_upper
    interior = r_lower - eta_upper, r_upper + eta_upper
    valid = (
        Fraction(10817, 100000) < q_lower < q_upper < Fraction(10818, 100000)
        and eta_upper < Fraction(42, 10000)
        and Fraction(835, 10000) < interior[0] < interior[1] < Fraction(920, 10000)
        and Fraction(1039, 10000) < convex[0] < convex[1] < Fraction(1124, 10000)
        and interior[1] < convex[0]
    )
    if not valid:
        raise ValueError("A rational probability bound failed.")
    return {
        "centre_type_probability_bounds": [0.0835, 0.0920],
        "each_convex_type_probability_bounds": [0.1039, 0.1124],
        "eta_upper_exact": str(eta_upper),
        "strict_gap_lower_exact": str(convex[0] - interior[1]),
        "verified": True,
    }


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
