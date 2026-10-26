# Evaluate orientation and incircle predicates exactly on binary64 coordinates.
def integer_coordinates(points) -> list[tuple[int, int]]:
    ratios = [
        [float(coordinate).as_integer_ratio() for coordinate in point]
        for point in points
    ]
    common = max((den for point in ratios for num, den in point))
    if common & common - 1:
        raise AssertionError("binary64 denominator is not a power of two")
    return [tuple((num * (common // den) for num, den in point)) for point in ratios]


def orientation(a, b, c) -> int:
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def incircle(a, b, c, d) -> int:
    ax, ay = (a[0] - d[0], a[1] - d[1])
    bx, by = (b[0] - d[0], b[1] - d[1])
    cx, cy = (c[0] - d[0], c[1] - d[1])
    return (
        (ax * ax + ay * ay) * (bx * cy - by * cx)
        - (bx * bx + by * by) * (ax * cy - ay * cx)
        + (cx * cx + cy * cy) * (ax * by - ay * bx)
    )
