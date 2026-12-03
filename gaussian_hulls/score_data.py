# In "The most probable convex hull", generate the relative ideal hull probabilities for the example with target weight seven.
from decimal import Decimal, localcontext
from itertools import combinations


def score_coordinates():
    weights = (2, 3, 4, 5)
    target = 7
    totals = sorted({sum(s) for k in range(5) for s in combinations(weights, k)})
    with localcontext() as ctx:
        ctx.prec = 50
        def point(weight):
            z = (weight - target) / Decimal(119)
            ratio = (1 + z) * (-z).exp()
            return f"({66 * weight / 14:.6f},{12000 * (ratio - Decimal('0.998')):.6f})"

        curve = [point(Decimal(i) / 16) for i in range(225)]
        dots = [rf"\fill[black!85] {point(Decimal(w))} circle[radius=.52mm];"
                for w in totals if w not in (6, 7)]
        names = [rf"\coordinate ({name}) at {point(Decimal(w))};"
                 for name, w in (("weightSix", 6), ("weightSeven", 7))]
    return "\n".join([r"\draw[scoreline] plot coordinates {", *curve, "};", *dots, *names]) + "\n"
