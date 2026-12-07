"""Exact checks of the centroid support bound after two facets are omitted."""

from fractions import Fraction

from covariance_check import BALL_WITNESS
from facet_balance import BALANCED_POLAR
from lift_check import Interval, dot, primal_vertices
from remaining_trees_check import WITNESSES
from section_covariance_check import CAP_TRIAL_HEIGHT_FIVE, WIDTH_WITNESS, feasible_point, width_bound


def normalize(raw, denominator, dimension):
    return [tuple(Fraction(x, denominator) for x in row[:dimension]) for row in raw]


def excluded(normals, pair, endpoints, normal, radius):
    boxes = [tuple(Interval(x-radius, x+radius) for x in row) for row in normals]
    if len(normal) == 2:
        points = [feasible_point(normals, t, Fraction(1)) for t in endpoints]
    else:
        vertices = primal_vertices(normals)
        points = [vertices[t] for t in endpoints]
    interior = []
    for x in points:
        inset = Fraction(99999, 100000)/(1 + radius * sum(map(abs, x)))
        y = tuple(c*inset for c in x)
        assert all(dot(a, y).upper < 1 for a in boxes)
        interior.append(y)
    i, j = pair
    difference = tuple(a-b for a,b in zip(boxes[i], boxes[j], strict=True))
    low = (-dot(difference, interior[0])).lower
    high = dot(difference, interior[1]).lower
    maximum_weight = 6 - Fraction(5, 2)*width_bound(low, high)
    assert maximum_weight > 0
    remaining_support = max(0, *(dot(a, normal).upper for k,a in enumerate(boxes) if k not in pair))
    support_needed = (-dot(boxes[i], normal) - dot(boxes[j], normal)).lower
    gap = support_needed - maximum_weight * remaining_support
    assert gap > 0
    return gap


def main():
    for label, normals, pair, endpoints, direction, denominator in (
        ("height-five planar", normalize(WITNESSES[0][1], WITNESSES[0][2], 2),
         (0, 1), ((5, 6), (2, 4)), (-28831, -19405), 10000),
        ("height-seven planar", normalize(WITNESSES[2][1], WITNESSES[2][2], 2),
         (0, 2), ((4, 5), (0, 7)), (-18418, -35508), 500),
        ("planar width test", normalize(WIDTH_WITNESS, 10**9, 2),
         (2, 7), ((0, 7), (1, 2)), (10000, -138654), 500),
        ("height-five cap test", normalize(CAP_TRIAL_HEIGHT_FIVE, 10**9, 2),
         (0, 1), ((5, 6), (2, 4)), (-29129, -19395), 100000),
        ("covariance-ball test", normalize(BALL_WITNESS, 10**8, 3),
         (5, 6), ((0, 2, 6), (0, 2, 5)), (-52296, -55983, -192878), 1000),
        ("facet-balance test", normalize(BALANCED_POLAR, 10**8, 3),
         (0, 7), ((5, 6, 7), (0, 1, 6)), (-88951, 10000, 10000), 1000),
    ):
        radius = Fraction(1, denominator)
        normal = tuple(Fraction(c, 10000) for c in direction)
        excluded(normals, pair, endpoints, normal, radius)
        print(f"Two-facet support bound excludes the {label} box of radius {radius}")


if __name__ == "__main__":
    main()
