"""Elementary facet moments and a modular rank test for the divergence system."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import factorial
import json
from pathlib import Path

from centroid_system import boundary_cycles
from lift_check import cross, dot, primal_vertices, volume_centroid
from topology_reduce import enumerations


@lru_cache(maxsize=None)
def moment_terms(degree):
    """Uniform barycentric moments on a triangle, indexed by ordered factors."""
    terms = []
    denominator = factorial(degree + 2)
    for choices in product(range(3), repeat=degree):
        numerator = 2
        for k in range(3):
            numerator *= factorial(choices.count(k))
        terms.append((choices, Fraction(numerator, denominator)))
    return tuple(terms)


def triangle_moment(triangle, coordinates):
    total = Fraction(0)
    for vertex_ids, coefficient in moment_terms(len(coordinates)):
        term = coefficient
        for vertex, coordinate in zip(vertex_ids, coordinates, strict=True):
            term *= triangle[vertex][coordinate]
        total += term
    return total


def indexed_triangles(faces, n):
    triangles = []
    for i, cycle in enumerate(boundary_cycles(faces, n)):
        for j, k in zip(cycle[1:-1], cycle[2:], strict=True):
            triangles.append((i, (cycle[0], j, k)))
    return triangles


def divergence_matrix(normals, faces, vertices, max_degree):
    t = indexed_triangles(faces, len(normals))
    triangles = [tuple(vertices[k] for k in ids) for i, ids in t]
    moments = {}
    for degree in range(max_degree + 1):
        for coordinates in combinations_with_replacement(range(3), degree):
            moments[coordinates] = [triangle_moment(tet, coordinates) for tet in triangles]
    rows = []
    for coordinates, values in moments.items():
        for axis in range(3):
            rhs = [0] * len(t)
            count = coordinates.count(axis)
            if count:
                cut = list(coordinates)
                cut.remove(axis)
                factor = Fraction(count, len(coordinates) + 2)
                rhs = [factor * moment for moment in moments[tuple(cut)]]
            rows.append([normals[i][axis] * val - r for (i, _), val, r in zip(t, values, rhs, strict=True)])
    return rows


def rank_modulo(rows, p):
    data = [[entry.numerator * pow(entry.denominator, -1, p) % p for entry in row] for row in rows]
    pivots = 0
    for i in range(len(data[0])):
        selected = next((j for j in range(pivots, len(data)) if data[j][i]), None)
        if selected is None:
            continue
        data[selected], data[pivots] = data[pivots], data[selected]
        inv = pow(data[pivots][i], -1, p)
        pivot = [(v * inv) % p for v in data[pivots]]
        for j in range(pivots + 1, len(data)):
            multiplier = data[j][i]
            if multiplier:
                data[j] = [(x - multiplier*y) % p for x, y in zip(data[j], pivot, strict=True)]
        pivots += 1
    return pivots


def main():
    samples = json.loads(Path(__file__).with_name("divergence_rank_samples.json").read_text())
    n, types = list(enumerations(8))[-1]
    assert n == 8 and len(types) == len(samples) == 14
    bound = 0
    for index, (faces, sample) in enumerate(zip(types, samples, strict=True), 1):
        normals = [tuple(Fraction(t) for t in a) for a in sample]
        tetrahedra = list(combinations(normals, 4))
        dependencies = [
            [(-1)**j * dot(a, cross(b, c))
             for j, (a, b, c) in enumerate(tetrahedron[:k] + tetrahedron[k + 1:] for k in range(4))]
            for tetrahedron in tetrahedra
        ]
        assert any(min(row) > 0 or max(row) < 0 for row in dependencies)
        p = primal_vertices(normals)
        assert set(p) == set(faces)
        centroid = volume_centroid(p)
        vertices = [tuple(x - v for x, v in zip(p[ids], centroid, strict=True)) for ids in faces]
        assert all(dot(a, centroid) < 1 for a in normals)
        normals = [tuple(x / (1 - dot(a, centroid)) for x in a) for a in normals]
        triangles = indexed_triangles(faces, n)
        volumes = [
            abs(dot(vertices[i], cross(vertices[j], vertices[k])))
            for _, (i, j, k) in triangles
        ]
        assert min(volumes) > 0
        columns = len(triangles)
        for degree in range(1, 5):
            matrix = divergence_matrix(normals, faces, vertices, degree)
            assert all(dot(row, volumes) == 0 for row in matrix)
            rank = rank_modulo(matrix, 2147483647)
            assert rank <= columns - 1
            if rank == columns - 1:
                print(f"Type {index}: degree {degree}, rank {rank} of {columns}")
                bound = max(bound, degree)
                break
        else:
            raise ArithmeticError(f"Type {index} has no verified full-rank minor")
    print(f"All 14 types have generic full rank by degree {bound}")


if __name__ == "__main__":
    main()
