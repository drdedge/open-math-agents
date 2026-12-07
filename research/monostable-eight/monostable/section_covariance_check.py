"""Exclude every three-dimensional lift of a box of planar polar normals."""

from fractions import Fraction
from functools import cmp_to_key

from lift_check import Interval, dot
from remaining_trees_check import WITNESSES


WIDTH_WITNESS = (
    (1000000000, 0), (533099346, 498893208), (58075239, 549114332),
    (-183047027, 451291212), (-329957086, 274960155), (-370780909, 76209551),
    (-319727094, -95181615), (-137628945, -212868940),
)
WIDTH_COVARIANCE = ((599400000, -133642430), (-133642430, 2009448538))
CAP_TRIAL_HEIGHT_FIVE = (
    (1000000000, 0), (614939988, 486599218), (460423979, -498421246),
    (200516200, 620504306), (-52174001, -437230959), (-147921041, 521688192),
    (-343225030, 292410301), (-372363187, 43657753),
)


def cross(a, b):
    return a[0] * b[1] - a[1] * b[0]


def feasible_point(normals, pair, rhs=Fraction(999, 1000)):
    a, b = (normals[i] for i in pair)
    scale = rhs / cross(a, b)
    return ((b[1] - a[1]) * scale, (a[0] - b[0]) * scale)


def width_bound(negative, positive):
    assert negative > 0 and positive > 0
    assert max(negative, positive) <= 3 * min(negative, positive)
    return (3 * negative**2 - 2 * negative * positive + 3 * positive**2) / 40


def verify(radius):
    parents, raw, denominator = WITNESSES[2]
    assert parents == (0, 1, 2, 3, 4, 5, 6)
    normals = [tuple(Fraction(c, denominator) for c in p[:2]) for p in raw]
    boxes = [tuple(Interval(x - radius, x + radius) for x in a) for a in normals]
    upper = [(Fraction(445), boxes[0]), (Fraction(478), boxes[2])]
    lower = []
    for weight, direction, min_pair, max_pair in (
        (Fraction(1), (5, -12), (3, 4), (0, 7)),
        (Fraction(5, 2), (13, 3), (5, 6), (0, 1)),
    ):
        left = feasible_point(normals, min_pair)
        right = feasible_point(normals, max_pair)
        for point in (left, right):
            assert all(dot(a, point).upper < 1 for a in boxes)
        lower.append((weight, direction, width_bound(-dot(direction, left), dot(direction, right))))

    # The sum of upper quadratic forms dominates the sum of lower ones,
    # but the upper scalar bounds sum to strictly less than the lower bounds.
    matrix = [
        [sum(w * a[i] * a[j] for w, a in upper)
         - sum(w * v[i] * v[j] for w, v, _ in lower) for j in range(2)]
        for i in range(2)
    ]
    assert matrix[0][0].lower > 0
    assert (matrix[0][0] * matrix[1][1] - matrix[0][1] * matrix[1][0]).lower > 0
    gap = sum(w * c for w, _, c in lower) - Fraction(3, 5) * sum(w for w, _ in upper)
    assert gap > 10
    return gap


def compare_directions(a, b):
    half_a = a[1] < 0 or (a[1] == 0 and a[0] < 0)
    half_b = b[1] < 0 or (b[1] == 0 and b[0] < 0)
    if half_a != half_b:
        return int(half_a) - int(half_b)
    direction = cross(a, b)
    return (direction < 0) - (direction > 0)


def verify_width_relaxation_witness():
    normals = [tuple(Fraction(x, 10**9) for x in a) for a in WIDTH_WITNESS]
    covariance = [tuple(Fraction(x, 10**9) for x in a) for a in WIDTH_COVARIANCE]
    assert covariance[0][0] > 0 and cross(*covariance) > 0
    points = []
    for i, a in enumerate(normals):
        j = (i + 1) % len(normals)
        assert cross(a, normals[j]) > 0
        p = feasible_point(normals, (i, j), Fraction(1))
        assert all(dot(b, p) == 1 if k in (i, j) else dot(b, p) < 1
                   for k, b in enumerate(normals))
        points.append(p)
        blockers = [k for k, b in enumerate(normals) if dot(a, b) > dot(a, a)]
        assert blockers == ([i - 1] if i else [])
        assert dot(a, tuple(dot(row, a) for row in covariance)) < Fraction(3, 5)
    assert all(dot(a, p) > -3 for a in normals for p in points)

    directions = normals + [tuple(-x for x in a) for a in normals]
    directions.sort(key=cmp_to_key(compare_directions))
    for left, right in zip(directions, directions[1:] + directions[:1], strict=True):
        assert cross(left, right) > 0
        mid = tuple(x + y for x, y in zip(left, right, strict=True))
        a = min(points, key=lambda p: dot(p, mid))
        b = max(points, key=lambda p: dot(p, mid))
        for ray in (left, right):
            assert dot(a, ray) == min(dot(p, ray) for p in points)
            assert dot(b, ray) == max(dot(p, ray) for p in points)
        # Inside this wedge, the same vertices support both interval ends.
        matrix = [
            [covariance[i][j] - (3*a[i]*a[j] + a[i]*b[j] + a[j]*b[i] + 3*b[i]*b[j])/40
             for j in range(2)]
            for i in range(2)
        ]
        L = tuple(dot(row, left) for row in matrix)
        R = tuple(dot(row, right) for row in matrix)
        p, q, r = dot(left, L), dot(right, R), dot(left, R)
        assert p > 0 and q > 0 and (r >= 0 or r*r < p*q)
    return len(directions)


def mixed_covariance_gap(normals, pair, factor, points, radius, inset):
    boxes = [tuple(Interval(x - radius, x + radius) for x in a) for a in normals]
    near_point, far_point, opposite_sum = [
        feasible_point(normals, vertices, inset) for vertices in points
    ]
    for point in (near_point, far_point, opposite_sum):
        assert all(dot(a, point).upper < 1 for a in boxes)
    first, second = (boxes[i] for i in pair)
    difference = tuple(factor*a - b for a, b in zip(first, second, strict=True))
    total = tuple(a + b for a, b in zip(first, second, strict=True))
    negative = (-dot(difference, near_point)).lower
    positive = dot(difference, far_point).lower
    opposing_support = (-dot(total, opposite_sum)).lower
    upper = Fraction(3, 5)*(1 + factor**2) - Fraction(2, 5)*factor*(opposing_support - 3)
    return width_bound(negative, positive) - upper


def cap_gap(normals, radius, pair, points):
    boxes = [tuple(Interval(x-radius, x+radius) for x in a) for a in normals]
    first, second = (boxes[i] for i in pair)
    forward = tuple(b-3*a for a, b in zip(first, second, strict=True))
    backward = tuple(-a-b for a, b in zip(first, second, strict=True))
    total = Fraction(-12)
    for direction, indices in zip((forward, backward), points, strict=True):
        point = feasible_point(normals, indices, Fraction(1))
        inset = Fraction(9999, 10000) / (1 + radius * sum(abs(x) for x in point))
        point = tuple(inset*x for x in point)
        assert all(dot(a, point).upper < 1 for a in boxes)
        total += dot(direction, point).lower
    return total


def main():
    radius = Fraction(1, 10000)
    gap = verify(radius)
    print(f"Excluded every volume-centered lift of the radius-{radius} planar box")
    print(f"Exact covariance gap > 10 (approximately {float(gap):.4f})")
    wedges = verify_width_relaxation_witness()
    print(f"A distinct height-seven planar witness passes the variance cuts on all {wedges} wedges")
    radius = Fraction(1, 250)
    normals = [tuple(Fraction(x, 10**9) for x in a) for a in WIDTH_WITNESS]
    gap = mixed_covariance_gap(normals, (0, 2), 1, ((4, 5), (0, 7), (6, 7)), radius, Fraction(97, 100))
    assert gap > Fraction(1, 5)
    print(f"Mixed covariance excludes all lifts of its radius-{radius} planar box, gap > 1/5")

    certificates = (
        ((0, 1), 2, ((6, 7), (0, 2), (4, 7)), Fraction(1, 1000), Fraction(199, 200)),
        ((0, 2), Fraction(3, 2), ((4, 5), (0, 7), (6, 7)), Fraction(1, 16000), Fraction(999, 1000)),
        ((0, 2), Fraction(2, 3), ((3, 4), (0, 7), (6, 7)), Fraction(1, 100), Fraction(94, 100)),
    )
    for i, ((_, raw, denominator), certificate) in enumerate(zip(WITNESSES, certificates, strict=True), 5):
        normals = [tuple(Fraction(x, denominator) for x in a[:2]) for a in raw]
        assert mixed_covariance_gap(normals, *certificate) > 0
        print(f"Mixed covariance excludes all lifts of the original height-{i} box, radius {certificate[3]}")

    original = [(raw, denominator) for _, raw, denominator in WITNESSES]
    for i, ((raw, denominator), certificate) in enumerate(zip(
        [*original, (WIDTH_WITNESS, 10**9), (CAP_TRIAL_HEIGHT_FIVE, 10**9)],
        ((Fraction(1, 200), (0, 3), ((6, 7), (4, 7))),
         (Fraction(1, 400), (0, 2), ((5, 6), (6, 7))),
         (Fraction(1, 80), (2, 0), ((0, 7), (6, 7))),
         (Fraction(1, 80), (2, 0), ((0, 7), (6, 7))),
         (Fraction(1, 350), (0, 2), ((4, 7), (6, 7)))), strict=True), 1):
        normals = [tuple(Fraction(x, denominator) for x in a[:2]) for a in raw]
        assert cap_gap(normals, *certificate) > 0
        print(f"The cap inequality excludes all lifts of projected box {i}, radius {certificate[0]}")


if __name__ == "__main__":
    main()
