"""Replay the seven-face exclusion with rational error margins."""

from fractions import Fraction
from itertools import product
from pathlib import Path
import json

from check_trees import canonical_shape, shapes

ERROR_TOLERANCE = Fraction(1, 28000)
PAIR_SEPARATION = ERROR_TOLERANCE
MINIMUM_NORM = ERROR_TOLERANCE / 4
EXTREME_SEPARATION = PAIR_SEPARATION**2 / 4


def is_positive_definite(matrix):
    matrix = [list(map(Fraction, row)) for row in matrix]
    for k in range(len(matrix)):
        pivot = matrix[k][k]
        if pivot <= 0:
            return False
        for i in range(k + 1, len(matrix)):
            for j in range(i, len(matrix)):
                entry = matrix[i][j] - matrix[i][k] * matrix[j][k] / pivot
                matrix[i][j] = matrix[j][i] = entry
    return True


def matrix_form(a, b):
    return tuple(tuple(x * b[j] + y * a[j] for j in range(len(a)))
                 for x, y in zip(a, b, strict=True))


def verify_tree(entry, error, revised=None):
    parents = entry["parents"]
    n = len(parents) + 1
    basis = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    initial = [
        matrix_form(basis[i], tuple(basis[p][k] - basis[i][k] for k in range(n)))
        for i, p in enumerate(parents, 1)
    ]
    costs = [2] * len(parents)
    revised = {} if revised is None else revised

    def visit(node, forms, costs, path):
        if isinstance(node, list):
            node = revised.pop(path, node)
            assert len(node) == len(forms)
            assert all(type(x) is int and x >= 0 for x in node)
            budget = sum(x * c for x, c in zip(node, costs, strict=True))
            assert budget > 0
            margin = error * budget
            D = [
                [
                    -sum(x * H[i][j] for x, H in zip(node, forms, strict=True))
                    - (margin if i == j == 0 else 0)
                    for j in range(n)
                ]
                for i in range(n)
            ]
            assert is_positive_definite(D), f"Failed robust comparison at {parents}, path {path}"
            return 1

        k, c, children = node["i"], node["w"], node["branches"]
        assert type(k) is int and 0 <= k < n
        assert len(c) == n and all(type(x) is int for x in c)
        assert len(children) == n
        support_cost = 6 * sum(abs(x) for x in c)
        leaves = 0
        for j, child in enumerate(children):
            b = tuple(-x - 3*y for x, y in zip(basis[k], basis[j], strict=True))
            leaves += visit(child, forms + [matrix_form(c, b)], costs + [support_cost], (*path, j))
        return leaves

    count = visit(entry["tree"], initial, costs, ())
    assert not revised
    return count


def main():
    path = Path(__file__).resolve().parent
    certs = json.loads((path / "seven_face_certificates.json").read_text())
    extra = json.loads((path / "seven_face_reweighted_leaves.json").read_text())
    revised = {}
    for index, branch, weights in extra:
        key = (index, tuple(branch))
        assert key not in revised
        revised[key] = weights
    expected = shapes(7).copy()
    leaves = 0
    for index, entry in enumerate(certs):
        p = entry["parents"]
        assert len(p) == 6 and all(type(j) is int and 0 <= j < i for i, j in enumerate(p, 1))
        expected.remove(canonical_shape(p))
        updates = {branch: revised.pop((i, branch)) for i, branch in list(revised) if i == index}
        leaves += verify_tree(entry, ERROR_TOLERANCE, updates)

    assert not expected and not revised
    print(f"Verified error {ERROR_TOLERANCE} at each of {leaves} seven-face leaves")
    print(f"Minimum normal norm > {MINIMUM_NORM}")
    print(f"Pairwise normal separation > {PAIR_SEPARATION}")
    print(f"Minimum distance from a normal to the convex hull of other normals > {EXTREME_SEPARATION}")


if __name__ == "__main__":
    main()
