"""Verify a covariance obstruction for a box of polar facet normals."""

from fractions import Fraction
from itertools import combinations

from lift_check import (
    HEIGHTS, XY, Interval, cross, difference, dot, primal_vertices, stable_faces,
    verify_bounded_box, volume_centroid,
)

UPPER_WEIGHTS = (40802, 57476, 3522, 600, 600, 600, 600, 600)
LOWER_FORMS = (
    ((0, 6, 7), (-3902, 9179, 714), 4678),
    ((0, 6, 7), (-3719, 9217, -1104), 4985),
    ((4, 5, 6), (7940, -1141, -5971), 7130),
    ((5, 6, 7), (9330, 3524, 733), 54940),
)

BALL_WITNESS = (
    (95417776, -6055811, -29298053),
    (69174758, 71714625, -8453738),
    (14517326, -70438957, 11324072),
    (43583165, 84491071, 26941956),
    (8317672, 71965482, 28900876),
    (1951227, 30615570, 95175962),
    (-58801397, 27073095, -76216785),
    (-35134335, -12106259, 7855373),
)
BALL_WITNESS_METRIC_FACTOR = (
    (100000000, 0, 0),
    (-17413232, 69479551, 0),
    (-31782302, 11228162, 11880),
)
BALL_WITNESS_PARENTS = (0, 0, 1, 3, 4, 5, 6)


def verify(radius):
    normals = [
        (Fraction(x, 10**6), Fraction(y, 10**6), Fraction(z, 100))
        for (x, y), z in zip(XY, HEIGHTS, strict=True)
    ]
    boxes = [tuple(Interval(t - radius, t + radius) for t in a) for a in normals]
    verify_bounded_box(boxes)
    vertices = primal_vertices(boxes)
    upper = [Fraction(t, 10**5) for t in UPPER_WEIGHTS]
    lower = [
        (vertices[ijk], tuple(Fraction(x, 10**4) for x in w), Fraction(t, 10**5))
        for ijk, w, t in LOWER_FORMS
    ]
    assert min(upper) >= 0 and min(t for _, _, t in lower) >= 0

    # The matrix S is the nonnegative combination of upper inequalities
    # minus the nonnegative combination of lower directional inequalities.
    matrix = [
        [
            sum(t * a[i] * a[j] for a, t in zip(boxes, upper, strict=True))
            - sum(t * w[i] * w[j] for _, w, t in lower)
            for j in range(3)
        ]
        for i in range(3)
    ]
    leading_minors = (
        matrix[0][0],
        matrix[0][0] * matrix[1][1] - matrix[0][1] * matrix[1][0],
        dot(cross(matrix[0], matrix[1]), matrix[2]),
    )
    assert all(d.lower > 0 for d in leading_minors)

    upper_bound = Fraction(3, 5) * sum(upper)
    lower_bound = sum(t * dot(w, v) * dot(w, v) for v, w, t in lower) * Fraction(1, 15)
    gap = lower_bound.lower - upper_bound
    assert gap > Fraction(1, 10)
    return gap


def verify_covariance_relaxation_witness():
    """A rational eight-vertex polar fits between B/3 and B in this gauge."""
    vertices = [tuple(Fraction(x, 10**8) for x in p) for p in BALL_WITNESS]
    assert all(dot(v, v) < 1 for v in vertices)
    facets = set()
    for i, j, k in combinations(range(len(vertices)), 3):
        a, b, c = vertices[i], vertices[j], vertices[k]
        normal = cross(difference(b, a), difference(c, a))
        offset = dot(normal, a)
        sides = [dot(normal, p) - offset for p in vertices]
        if min(sides) < 0 < max(sides) or not any(sides):
            continue
        if max(sides) > 0:
            offset = -offset
        assert offset > 0 and 9 * offset**2 > dot(normal, normal)
        facets.add(tuple(i for i, value in enumerate(sides) if value == 0))
    assert len(facets) == 12 and all(len(f) == 3 for f in facets)
    assert set().union(*map(set, facets)) == set(range(len(vertices)))

    factor = [tuple(Fraction(x, 10**8) for x in row) for row in BALL_WITNESS_METRIC_FACTOR]
    assert all(factor[i][i] > 0 for i in range(3))
    physical = [tuple(dot(v, axis) for axis in zip(*factor, strict=True)) for v in vertices]
    for i, parent in enumerate(BALL_WITNESS_PARENTS, 1):
        blockers = [j for j, w in enumerate(physical) if dot(physical[i], difference(w, physical[i])) > 0]
        assert blockers == [parent]
    assert stable_faces(physical) == [0]

    primal = primal_vertices(vertices)
    assert set(primal) == facets
    centroid = volume_centroid(primal)
    assert centroid[0] < -Fraction(1, 2)
    centered_polar = [
        tuple(t / (1 - dot(v, centroid)) for t in a)
        for v, a in zip(vertices, physical, strict=True)
    ]
    return stable_faces(centered_polar)


if __name__ == "__main__":
    radius = Fraction(1, 2000)
    gap = verify(radius)
    print(f"Verified covariance contradiction on radius-{radius} normal box")
    print(f"Certified separation gap > 1/10 (approximately {float(gap):.5f})")
    stable = verify_covariance_relaxation_witness()
    assert len(stable) > 1
    print("A second rational solid passes the ball and blocker tests.")
    print("Its stable face indices about the uniform centroid:", stable)
