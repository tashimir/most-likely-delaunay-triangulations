# Compute rational probability bounds and draw the four-centre counterexample.
from pathlib import Path
from fractions import Fraction as F
from math import comb, factorial, isqrt
import itertools, json, sys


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


def render(cert, out):
    import numpy as np
    import matplotlib

    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    from matplotlib.collections import LineCollection
    import latex_style

    ink = "#243C47"
    blue = "#2875B7"
    orange = "#DB7627"
    out = Path(out)
    out.mkdir(parents=True, exist_ok=True)
    fig = plt.figure(figsize=(6.25, 3.45), facecolor="white")
    axes = [
        fig.add_axes([0.03, 0.36, 0.26, 0.48]),
        fig.add_axes([0.355, 0.36, 0.26, 0.48]),
    ]
    for ax, points, faces, colour in zip(
        axes,
        [cert["centres"], cert["convex_representative"]],
        [cert["centre_type"]["faces"], cert["convex_type"]["faces"]],
        [orange, blue],
    ):
        p = np.array(points)
        edges = sorted(
            {tuple(sorted(e)) for f in faces for e in itertools.combinations(f, 2)}
        )
        ax.add_collection(
            LineCollection(p[np.array(edges)], colors=colour, linewidths=1.1)
        )
        ax.scatter(p[:, 0], p[:, 1], s=20, color=ink, zorder=3)
        for i, xy in enumerate(p):
            off = [(-8, -10), (6, -10), (4, 5), (7, -3)][i]
            if len(faces) == 2 and i == 3:
                off = (-9, 6)
            ax.annotate(
                "$" + "ABCD"[i] + "$",
                xy,
                xytext=off,
                textcoords="offset points",
                fontsize=10,
            )
        ax.set_aspect("equal")
        ax.set_xlim(-1.4, 1.4)
        ax.set_ylim(-1.35, 1.85)
        ax.axis("off")
    fig.text(
        0.02, 0.94, "(a) Centres: $T_0=\\mathrm{DT}(\\mu)$", fontsize=9.5, color=ink
    )
    fig.text(0.35, 0.94, "(b) Representative of $T_1$", fontsize=9.5, color=ink)
    fig.text(0.16, 0.31, "$\\{ABD,ACD,BCD\\}$", ha="center", fontsize=9, color=ink)
    fig.text(0.485, 0.31, "$\\{ABC,ACD\\}$", ha="center", fontsize=9, color=ink)
    fig.text(0.16, 0.25, "Three hull vertices", ha="center", fontsize=8.5, color=ink)
    fig.text(0.485, 0.25, "Four hull vertices", ha="center", fontsize=8.5, color=ink)
    ax = fig.add_axes([0.735, 0.37, 0.25, 0.4])
    for y, (lo, hi), colour, label in zip(
        [0, 1],
        [(8.35, 9.2), (10.39, 11.24)],
        [orange, blue],
        ["$p_\\mu(T_0)$", "$p_\\mu(T_1)$"],
    ):
        ax.plot([lo, hi], [y, y], color=colour, lw=3, solid_capstyle="butt")
        ax.plot([lo, lo], [y - 0.075, y + 0.075], color=colour, lw=1)
        ax.plot([hi, hi], [y - 0.075, y + 0.075], color=colour, lw=1)
        ax.text(
            (lo + hi) / 2,
            y + 0.2,
            f"{lo:.2f}--{hi:.2f}" + "\\%",
            ha="center",
            fontsize=8.7,
            color=ink,
        )
        ax.text(7.95, y, label, ha="right", va="center", fontsize=9, color=ink)
    ax.set_xlim(8, 11.6)
    ax.set_ylim(-0.55, 1.65)
    ax.set_yticks([])
    ax.set_xticks([8, 9, 10, 11])
    ax.tick_params(axis="x", labelsize=8, width=0.5, length=2)
    for side in ["top", "left", "right"]:
        ax.spines[side].set_visible(False)
    ax.spines["bottom"].set_linewidth(0.5)
    ax.set_xlabel("Probability (\\%)", fontsize=9)
    fig.text(0.69, 0.94, "(c) Certified intervals", fontsize=9.5, color=ink)
    fig.text(
        0.5,
        0.125,
        "$\\mu_A=(-1,-1),\\quad\\mu_B=(1,-1),\\quad\\mu_C=(0,1),\\quad\\mu_D=(0,0)$",
        ha="center",
        fontsize=9,
        color=ink,
    )
    fig.text(
        0.5,
        0.035,
        "$X_i\\sim N_2(\\mu_i,20^2I_2)$ independently; $p_\\mu(T_1)>p_\\mu(T_0)$.",
        ha="center",
        fontsize=9,
        color=ink,
    )
    fig.savefig(out / "concrete_counterexample.pdf", dpi=400)
    fig.savefig(out / "concrete_counterexample.png", dpi=220)
    plt.close(fig)
    (out / "concrete_counterexample_certificate.json").write_text(
        json.dumps(cert, indent=2) + "\n"
    )


if __name__ == "__main__":
    cert = certificate()
    if len(sys.argv) > 1 and sys.argv[1] == "--verify":
        print(
            json.dumps(
                {
                    k: cert[k]
                    for k in [
                        "centre_probability",
                        "convex_probability",
                        "strict_gap_lower",
                    ]
                },
                indent=2,
            )
        )
    else:
        render(cert, sys.argv[1])
