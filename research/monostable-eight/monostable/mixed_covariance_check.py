"""Exact mixed-moment obstructions on two boxes of polar normals."""

from fractions import Fraction

from covariance_check import BALL_WITNESS
from facet_balance import BALANCED_POLAR
from lift_check import Interval, cross, dot, primal_vertices


CERTIFICATES = (
    (BALL_WITNESS, (
        (0, 2, (5, 6, 7), 223747), (0, 3, (2, 6, 7), 218551),
        (0, 6, (2, 5, 7), 119695), (1, 2, (5, 6, 7), 121790),
        (1, 5, (2, 6, 7), 146744), (1, 6, (2, 5, 7), 169473),
    )),
    (BALANCED_POLAR, (
        (0, 1, (2, 6, 7), 101060), (0, 2, (5, 6, 7), 354775),
        (0, 5, (2, 6, 7), 327733), (0, 6, (2, 5, 7), 216431),
    )),
)


def verify(raw, certificate, radius):
    normals = [tuple(Fraction(x, 10**8) for x in a) for a in raw]
    points = primal_vertices(normals)
    boxes = [tuple(Interval(x-radius, x+radius) for x in v) for v in normals]
    rows = []
    for i, j, vertex, multiplier in certificate:
        point = tuple(x * Fraction(99, 100) for x in points[vertex])
        assert all(dot(point, a).upper < 1 for a in boxes)
        p, q = boxes[i], boxes[j]
        rhs = (3 + dot(point, tuple(x+y for x, y in zip(p, q, strict=True)))) / 5
        matrix = [[-(p[i]*q[j] + p[j]*q[i])/2 for j in range(3)] for i in range(3)]
        assert multiplier > 0
        rows.append((Fraction(multiplier, 10**6), rhs, matrix))
    for a in boxes:
        rows.append((Fraction(1, 200), Fraction(3, 5), [[x*y for y in a] for x in a]))

    matrix = [[sum(w*m[i][j] for w, _, m in rows) for j in range(3)] for i in range(3)]
    minors = (matrix[0][0], matrix[0][0]*matrix[1][1] - matrix[0][1]*matrix[0][1],
              dot(cross(matrix[0], matrix[1]), matrix[2]))
    assert all(d.lower > 0 for d in minors)
    rhs = sum(w*b for w, b, _ in rows)
    assert rhs.upper < 0


def main():
    radius = Fraction(1, 1000)
    for i, (normals, certificate) in enumerate(CERTIFICATES, 1):
        verify(normals, certificate, radius)
        print(f"Mixed covariance excludes centered polar box {i}, radius {radius}")


if __name__ == "__main__":
    main()
