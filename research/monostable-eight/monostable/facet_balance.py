"""Exact linear infeasibility certificates for the four relaxed polars."""

from fractions import Fraction
from itertools import product

from covariance_check import BALL_WITNESS
from lift_check import difference, dot, primal_vertices, stable_faces, volume_centroid
from remaining_trees_check import WITNESSES

SUPPORTS = (
    (0, 4, 5, 6, 10, 13, 14, 15, 16, 17, 25, 26, 27, 31, 32, 33, 35, 36, 43,
     44, 46, 47, 57, 62, 65, 66, 73, 74, 75, 83, 90, 110),
    (3, 4, 5, 8, 10, 14, 15, 16, 17, 21, 23, 25, 26, 30, 31, 33, 35, 36, 37,
     42, 43, 44, 46, 57, 62, 63, 65, 66, 74, 77, 79, 83, 84),
    (0, 4, 5, 10, 13, 14, 16, 17, 25, 26, 27, 30, 31, 32, 33, 35, 36, 44, 45,
     46, 47, 56, 57, 63, 65, 66, 73, 74, 75, 83, 84, 92, 101),
    (0, 3, 4, 5, 9, 13, 16, 17, 25, 26, 30, 31, 32, 34, 35, 36, 38, 42, 44,
     45, 46, 47, 49, 57, 58, 61, 65, 74, 82, 84, 86, 92, 110),
)

BALANCED_POLAR = (
    (86808221, -100009992, -100009650),
    (100000000, 0, 0),
    (-28485704, -92377553, -61005187),
    (77156255, 36329516, 34583198),
    (38863833, 71307020, 29206904),
    (0, 100000000, 0),
    (0, 0, 100000000),
    (-35282483, 36971383, 24417532),
)
BALANCED_METRIC_FACTOR = (
    (100000000, 0, 0),
    (4695389, 66079683, 0),
    (-18459605, 58394648, 15760),
)
ACTIVE_ROWS = (1, 9, 26, 28, 30, 36, 37, 38, 50, 63)
FACET_CORE_SUPPORT = (
    2, 3, 4, 5, 6, 8, 16, 17, 24, 25, 31, 34, 36, 38, 42, 45, 46, 47, 73,
    74, 78, 81, 86, 112, 119, 126, 131, 140, 141, 148, 155, 166, 167,
)


def rows(normals):
    """Return (coefficients, right side) rows of the system Mx <= r."""
    n = len(normals)
    width = 4 * n
    equations = []
    for k in range(4):
        row = [0] * width
        row[k::4] = [1] * n
        equations.append((*row, int(k == 0)))
    for k, j in product(range(4), range(3)):
        row = [0] * width
        row[k::4] = [a[j] for a in normals]
        equations.append((*row, Fraction(int(k == j + 1), 3)))

    constraints = []
    for i in range(n):
        for j in range(n):
            row = [0] * width
            row[4*i] = -1
            if i != j:
                # The j=i slot below is used for nonnegative facet weight.
                row[4*i+1:4*i+4] = normals[j]
            constraints.append((*row, 0))
        row = [0] * width
        row[4*i:4*i+4] = [-1, *normals[i]]
        equations.append((*row, 0))

    # Put the nonnegative-weight inequality first in each facet block.
    constraints = [
        constraints[8*i + j]
        for i in range(n)
        for j in (i, *(k for k in range(n) if k != i))
    ]
    return [*equations, *(tuple(-x for x in row) for row in equations), *constraints]


def multipliers(augmented):
    """Solve the transposed supported system by rational elimination."""
    matrix = [list(map(Fraction, row)) for row in augmented]
    n = len(matrix[0]) - 1
    for k in range(n):
        pivot = next(i for i in range(k, len(matrix)) if matrix[i][k])
        matrix[k], matrix[pivot] = matrix[pivot], matrix[k]
        val = matrix[k][k]
        matrix[k] = [x / val for x in matrix[k]]
        for i in range(len(matrix)):
            if i == k or not matrix[i][k]:
                continue
            factor = matrix[i][k]
            matrix[i] = [x - factor*y for x, y in zip(matrix[i], matrix[k], strict=True)]
    assert all(not any(row) for row in matrix[n:])
    return [matrix[i][-1] for i in range(n)]


def verify_balance_witness():
    """Check a different rational polar that passes the facet-balance conditions."""
    normals = [tuple(Fraction(x, 10**8) for x in a) for a in BALANCED_POLAR]
    system = rows(normals)
    equations = [(*row[:-1], 0, row[-1]) for row in system[:24]]
    inequalities = [(*row[:-1], 1, row[-1]) for row in system[48:]]
    for i in range(8):
        cap = [0] * 34
        cap[4*i] = cap[-2] = 1
        cap[-1] = Fraction(1, 4)
        inequalities.append(cap)

    selected = equations[:23] + [inequalities[i] for i in ACTIVE_ROWS]
    solution = multipliers(selected)
    assert solution[-1] > Fraction(1, 10**7)
    assert all(dot(row[:-1], solution) == row[-1] for row in equations)
    assert all(dot(row[:-1], solution) <= row[-1] for row in inequalities)

    factor = [tuple(Fraction(x, 10**8) for x in row) for row in BALANCED_METRIC_FACTOR]
    assert factor[0][0] * factor[1][1] * factor[2][2] > 0
    physical = [tuple(dot(a, axis) for axis in zip(*factor, strict=True)) for a in normals]
    parents = (0, 0, 1, 3, 4, 5, 6)
    for i, p in enumerate(parents, 1):
        blockers = [j for j, v in enumerate(physical)
                    if dot(physical[i], difference(v, physical[i])) > 0]
        assert blockers == [p]
    assert stable_faces(physical) == [0]

    # The positive weights and spanning normals prove the primal is bounded.
    # Strict facet inequalities at the b_i/w_i prove irredundancy.
    primal = primal_vertices(normals)
    assert len(primal) == 12
    centroid = volume_centroid(primal)
    translated = [
        tuple(x / (1 - dot(a, centroid)) for x in b)
        for a, b in zip(normals, physical, strict=True)
    ]
    result = stable_faces(translated)
    assert len(result) > 1

    # A uniform facet centroid also satisfies (3c_i-v)/2 in its face
    # for each vertex v of that face. Add the resulting linear constraints.
    for i in range(8):
        vertices = [v for indices, v in primal.items() if i in indices]
        for j, a in enumerate(normals):
            if j == i:
                continue
            slack = max(1 - dot(a, v) for v in vertices)
            row = [0] * 32
            row[4*i] = -1 + slack/3
            row[4*i+1:4*i+4] = a
            system.append((*row, 0))
    verify_infeasibility(system, FACET_CORE_SUPPORT)
    return result


def verify_infeasibility(system, support):
    selected = [system[j] for j in support]
    target = [0] * 32 + [-1]
    weights = multipliers([(*column, rhs) for column, rhs in zip(zip(*selected), target, strict=True)])
    assert all(w >= 0 for w in weights)
    observed = [dot(weights, column) for column in zip(*selected)]
    assert observed == target


def main():
    polars = [
        [(Fraction(x, d), Fraction(y, d), Fraction(z, 1000)) for x, y, z in raw]
        for _, raw, d in WITNESSES
    ]
    polars.append([tuple(Fraction(x, 10**8) for x in a) for a in BALL_WITNESS])

    for i, (normals, support) in enumerate(zip(polars, SUPPORTS, strict=True), 1):
        verify_infeasibility(rows(normals), support)
        print(f"Polar {i}: exact infeasibility of the facet centroid and weight equations")
    stable = verify_balance_witness()
    print("A fifth polar passes the facet-balance and blocker tests.")
    print("Its stable face indices about the uniform centroid:", stable)
    print("The exact facet-centroid core inequalities rule out the fifth polar.")


if __name__ == "__main__":
    main()
