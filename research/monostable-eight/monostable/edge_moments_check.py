"""Replay the shared-edge volume identities on all simple eight-face types."""

from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

from centroid_system import boundary_cycles
from divergence_check import indexed_triangles
from lift_check import cross, difference, dot, primal_vertices, volume_centroid
from topology_reduce import enumerations


def determinant(u, v, w):
    return dot(u, cross(v, w))


def positive_semidefinite(matrix):
    """Eliminate positive pivots until the remaining form is identically zero."""
    while matrix:
        if any(row[i] < 0 for i, row in enumerate(matrix)):
            return False
        pivot = next((i for i, row in enumerate(matrix) if row[i] > 0), None)
        if pivot is None:
            return not any(x for row in matrix for x in row)
        indices = [i for i in range(len(matrix)) if i != pivot]
        matrix = [[matrix[i][j] - matrix[i][pivot] * matrix[pivot][j] / matrix[pivot][pivot]
                   for j in indices] for i in indices]
    return True


def check_chart(faces, normals):
    primal = primal_vertices(normals)
    assert set(primal) == set(faces)
    vertices = [primal[f] for f in faces]

    def volume6(ids):
        u, *others = (vertices[k] for k in ids)
        return abs(determinant(*(difference(v, u) for v in others)))

    ids = max(combinations(range(len(vertices)), 4), key=volume6)
    u, *others = (vertices[k] for k in ids)
    p, q, r = (difference(v, u) for v in others)
    axes = (cross(q, r), cross(r, p), cross(p, q))
    det = dot(p, axes[0])

    def chart(vertex):
        return tuple(dot(axis, difference(vertex, u)) / det for axis in axes)

    center = chart(volume_centroid(primal))
    corners = [vertices[k] for k in ids]
    data = []
    for a in normals:
        values = [1 - dot(a, x) for x in corners]
        assert all(w >= 0 for w in values)
        weights = [w / sum(values) for w in values]
        data.append((weights[0], tuple(weights[0] - v for v in weights[1:])))
    v = [chart(x) for x in vertices]
    base = (Fraction(1, 4),) * 3
    assert all(h - dot(n, base) == Fraction(1, 4) for h, n in data)

    edge = {}
    hessian = [[0 for _ in data] for _ in data]
    for i, cycle in enumerate(boundary_cycles(faces, 8)):
        for j, k in zip(cycle, cycle[1:] + cycle[:1], strict=True):
            neighbor, = (set(faces[j]) & set(faces[k])) - {i}
            vector = cross(data[i][1], data[neighbor][1])
            displacement = difference(v[k], v[j])
            coeff = dot(displacement, vector) / dot(vector, vector)
            assert displacement == tuple(coeff * x for x in vector)
            key = tuple(sorted((j, k)))
            assert key not in edge or coeff == edge[key]
            edge[key] = coeff
            hessian[i][neighbor] = abs(coeff)
    assert len(edge) == 18
    assert min(edge.values()) > 0 or max(edge.values()) < 0

    moments = [0, 0, 0]
    total = 0
    for i, (a, j, k) in indexed_triangles(faces, 8):
        neighbor, = (set(faces[j]) & set(faces[k])) - {i}
        h, normal = data[neighbor]
        weight = edge[tuple(sorted((j, k)))] * (h - dot(normal, v[a])) / 4
        signed = determinant(*(difference(v[t], base) for t in (a, j, k)))
        assert weight == signed and weight != 0
        total += weight
        for axis in range(3):
            moments[axis] += weight * (base[axis] + v[a][axis] + v[j][axis] + v[k][axis])
    assert 1 <= abs(total) <= 23
    assert tuple(m / (4 * total) for m in moments) == center

    facet_normals = [n for _, n in data]
    for i, a in enumerate(facet_normals):
        row = hessian[i]
        row[i] = -sum(d * dot(a, b) for d, b in zip(row, facet_normals, strict=True)) / dot(a, a)
        assert all(dot(row, axis) == 0 for axis in zip(*facet_normals, strict=True))
    rows = [sum(row) for row in hessian]
    assert all(w > 0 for w in rows)
    assert sum(rows) == 16 * abs(total)
    slack = [[x * y - sum(rows) * hessian[i][j] for j, y in enumerate(rows)]
             for i, x in enumerate(rows)]
    assert positive_semidefinite(slack)


def main():
    path = Path(__file__).with_name("divergence_rank_samples.json")
    samples = json.loads(path.read_text())
    _, types = list(enumerations(8))[-1]
    for i, (faces, sample) in enumerate(zip(types, samples, strict=True), 1):
        check_chart(faces, [tuple(map(Fraction, a)) for a in sample])
        print(f"Type {i}: verified all 18 shared edges, 20 cone volumes and the volume Hessian")


if __name__ == "__main__":
    main()
