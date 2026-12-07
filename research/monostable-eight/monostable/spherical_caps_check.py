"""Exact cap-area bounds for the three surviving eight-face blocker trees."""

from bisect import bisect_left, bisect_right
from fractions import Fraction
import json
from math import factorial, isqrt
from pathlib import Path

from check_trees import canonical_shape, shapes
from remaining_trees_check import WITNESSES


ANGLE_SCALE = 4096
RADIUS_CELLS = 128
LATITUDE_CELLS = 16
PI_LOWER = Fraction(223, 71)


def cosine_series(angle, degree):
    assert 0 <= angle <= Fraction(3, 2)
    return sum((-angle**2)**k / factorial(2*k) for k in range(degree + 1))


def cosine_tables():
    """Lower and upper Taylor bounds for cosine on [0, 3/2]."""
    lower, upper = [], []
    for tick in range(3 * ANGLE_SCALE // 2 + 1):
        angle = Fraction(tick, ANGLE_SCALE)
        partial = cosine_series(angle, 5)
        assert partial > 0
        lower.append(-partial**2)
        upper.append(-(partial + angle**12 / factorial(12))**2)
    assert all(a < b for a, b in zip(lower, lower[1:]))
    assert all(a < b for a, b in zip(upper, upper[1:]))
    return lower, upper


def angle_bounds(tables):
    lower_cos, upper_cos = tables
    # acos bounds in integer ticks, taking the square of its nonnegative argument.
    def angle_lower(square):
        return max(0, bisect_right(lower_cos, -square) - 1)

    def angle_upper(square):
        bound = bisect_left(upper_cos, -square)
        assert bound < len(upper_cos)
        return bound

    return angle_lower, angle_upper


def path_totals(transitions, terminal=None):
    terminal = [0] * len(transitions) if terminal is None else terminal
    scores = terminal
    totals = [scores]
    for _ in range(7):
        scores = [max(terminal[i], max(cost + scores[j] for j, cost in enumerate(row)))
                  for i, row in enumerate(transitions)]
        totals.append(scores)
    return totals


def branch_gains(ball, tables):
    angle_lower, angle_upper = angle_bounds(tables)
    radius = [ball + (1-ball)*Fraction(j, RADIUS_CELLS) for j in range(RADIUS_CELLS + 1)]
    squared_ratios = [(ball/r)**2 for r in radius]
    sin_upper = []
    for ratio in squared_ratios[1:]:
        square = (1-ratio) * ANGLE_SCALE**2
        floor = isqrt(square.numerator // square.denominator)
        sin_upper.append(floor + (floor*floor < square))

    slices = []
    for child, limit in enumerate(sin_upper):
        latitude = [1 - Fraction(j*limit, LATITUDE_CELLS*ANGLE_SCALE)**2 for j in range(LATITUDE_CELLS)]
        assert all(c > 0 for c in latitude)
        child_halfwidth = [angle_upper(squared_ratios[child+1]/c) for c in latitude]
        slices.append(list(zip(latitude, child_halfwidth, strict=True)))

    transitions = []
    for parent in range(RADIUS_CELLS):
        row = []
        for child in range(parent + 1):
            angle = angle_upper((radius[child]/radius[parent+1])**2)
            overhang = 0
            for latitude, child_halfwidth in slices[child]:
                parent_halfwidth = angle_lower(squared_ratios[parent]/latitude)
                gap = max(0, parent_halfwidth - child_halfwidth)
                overhang += min(2*child_halfwidth, max(0, angle-gap))
            row.append(2 * overhang * sin_upper[child])
        transitions.append(row)

    return [Fraction(scores[-1], LATITUDE_CELLS*ANGLE_SCALE**2)
            for scores in path_totals(transitions)]


def circle_total(ball, anisotropy, branches, tables):
    angle_lower, angle_upper = angle_bounds(tables)
    cells = 400
    out_of_plane = Fraction(9, anisotropy)
    assert 0 < out_of_plane < 1
    component_squared = ball**2 * out_of_plane
    radius = [ball + (1-ball)*Fraction(j, cells) for j in range(cells + 1)]
    low_alpha = [angle_lower((ball/r)**2) for r in radius[:-1]]
    high_alpha = [angle_upper((ball/r)**2) for r in radius[1:]]
    transitions = []
    turns = []
    for parent in range(cells):
        row = []
        angles = []
        for child in range(parent + 1):
            lo, hi = radius[child], radius[parent+1]
            cos_angle = (lo**2 - component_squared) / (lo*hi - component_squared)
            angle = angle_upper(cos_angle**2)
            angles.append(angle)
            difference = max(0, low_alpha[parent] - high_alpha[child])
            row.append(min(2*high_alpha[child], max(0, angle-difference)))
        transitions.append(row)
        turns.append(angles)
    totals = path_totals(transitions)
    direct = max(2*high_alpha[root] + sum(totals[n][root] for n in branches) for root in range(cells))
    # The bound by the turn plus alpha_child - alpha_parent telescopes.
    # Insert an empty branch for a chain so the root's two halfwidths cancel.
    telescoping = path_totals(turns, high_alpha)
    pair = branches if len(branches) == 2 else (*branches, 0)
    combined = max(sum(telescoping[n][root] for n in pair) for root in range(cells))
    return Fraction(min(direct, combined), ANGLE_SCALE)


def axial_crossing():
    for height, ratio, alpha, beta, length in (
        (5, Fraction(42, 5), 774, 1309, 526),
        (6, Fraction(17, 2), 771, 1332, 535),
        (7, Fraction(171, 20), 770, 1345, 555),
    ):
        alpha, beta, length = (Fraction(x, 1000) for x in (alpha, beta, length))
        near = cosine_series(alpha, 6)
        far = cosine_series(beta, 7)
        assert near > 0 and near**2 < ratio/(ratio+8)
        assert far > 0 and far**2 > 1-ratio/9
        x = (9-ratio)/(9+ratio)
        log_upper = 2*(sum(x**(2*j+1)/(2*j+1) for j in range(5)) + x**11/(11*(1-x*x)))
        assert length**2 > (height-1)*log_upper
        assert beta - alpha > length
        print(f"Height {height}: ratio of second to first covariance eigenvalue ≥{ratio} excluded")


def main():
    tables = cosine_tables()
    path = Path(__file__).with_name("tree_certificates.json")
    removed = {canonical_shape(entry["parents"]) for entry in json.loads(path.read_text())}
    residual = shapes(8) - removed
    assert residual == {canonical_shape(parents) for parents, _, _ in WITNESSES}
    thresholds = {(5, 2): Fraction(1, 5), (6, 1): Fraction(37, 200), (7,): Fraction(29, 200)}
    for parents, _, _ in WITNESSES:
        assert all(parents.count(i) <= 1 for i in range(1, 8))
        depths = [0] * 8
        for i, parent in enumerate(parents, 1):
            depths[i] = depths[parent] + 1
        branches = tuple(sorted((depths[i] for i in range(1, 8) if i not in parents), reverse=True))
        ball = thresholds[branches]
        gains = branch_gains(ball, tables)
        maximum_gain = sum(gains[n] for n in branches)
        missing_area = 2 * PI_LOWER * (1 + ball) - maximum_gain
        assert missing_area > 0
        print(f"Branch lengths {branches}: inradius {ball} excluded; certified area gap {missing_area}")
    for branches, ball, anisotropy in (
        ((5, 2), Fraction(5, 16), 45),
        ((6, 1), Fraction(5, 16), 21),
        ((6, 1), Fraction(3, 10), 30),
        ((6, 1), Fraction(29, 100), 50),
        ((7,), Fraction(5, 16), 13),
        ((7,), Fraction(23, 100), 50),
    ):
        measure = circle_total(ball, anisotropy, branches, tables)
        missing_length = 2 * PI_LOWER - measure
        assert missing_length > 0
        first_ratio = 1 / (3 * ball)**2
        print(f"Branch lengths {branches}: ratios ≤{first_ratio} and ≥{anisotropy} excluded; "
              f"certified circle gap {missing_length}")
    axial_crossing()


if __name__ == "__main__":
    main()
