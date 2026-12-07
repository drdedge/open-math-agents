"""Verify affine-family exclusions on rational boxes of uncentered polar normals."""

from fractions import Fraction
from itertools import combinations
from pathlib import Path
import json

from lift_check import (
    Interval, cross, difference, dot, primal_vertices, scale, sum_vectors,
)
from separation_check import is_positive_definite

GRID = 10**18


def outward(value):
    if not isinstance(value, Interval) or value.lower == value.upper:
        return value
    lo = (value.lower * GRID).__floor__()
    hi = (value.upper * GRID).__ceil__()
    return Interval(Fraction(lo, GRID), Fraction(hi, GRID))


def positive_hull(normals):
    for group in combinations(normals, 4):
        signs = []
        for i in range(4):
            a, b, c = group[:i] + group[i+1:]
            value = Interval.coerce((-1)**i * dot(a, cross(b, c)))
            signs.append(value)
        if all(x.lower > 0 for x in signs) or all(x.upper < 0 for x in signs):
            return
    raise ArithmeticError("No verified interior tetrahedron of polar normals")


def centroid(vertices, n):
    moment = (0, 0, 0)
    weight = 0
    for i in range(n):
        face = {ids: point for ids, point in vertices.items() if i in ids}
        assert len(face) >= 3
        center = scale(sum_vectors(face.values()), Fraction(1, len(face)))
        for x, y in combinations(face, 2):
            if len(set(x) & set(y)) != 2:
                continue
            v, w = face[x], face[y]
            signed = Interval.coerce(dot(center, cross(v, w)))
            if signed.upper < 0:
                signed = -signed
            assert signed.lower > 0
            weight += signed
            shift = scale(sum_vectors((center, v, w)), signed)
            moment = tuple(m + s for m, s in zip(moment, shift, strict=True))
    return tuple(x / (4 * weight) for x in moment)


def box_geometry(normals, centered_chart=False):
    positive_hull(normals)
    vertices = primal_vertices(normals)
    n = len(normals)
    assert len(vertices) == 2 * n - 4
    if centered_chart:
        centered = normals
    else:
        vertices = {ids: tuple(outward(c) for c in v) for ids, v in vertices.items()}
        g = tuple(outward(x) for x in centroid(vertices, n))
        centered = []
        for a in normals:
            gap = 1 - dot(a, g)
            assert gap.lower > 0
            centered.append(tuple(outward(Interval.coerce(x) / gap) for x in a))
    adjacency = [set() for _ in range(n)]
    for triangle in vertices:
        for i, j in combinations(triangle, 2):
            adjacency[i].add(j)
            adjacency[j].add(i)
    return centered, adjacency


def symmetric_form(a, b):
    return tuple(tuple(x * v + y * u for u, v in zip(a, b, strict=True))
                 for x, y in zip(a, b, strict=True))


def root_forms(a, root):
    a0 = a[root]
    center = symmetric_form(a0, a0)
    return [
        tuple(tuple(Fraction(99, 100) * p - q for p, q in zip(b, c, strict=True))
              for b, c in zip(center, symmetric_form(w, w), strict=True))
        for i, w in enumerate(a) if i != root
    ]


def energy_form(a, root, direction):
    """A scalar test of the Schur block for the transverse energy."""
    n = len(a)
    assert len(direction) == n + 1
    z, weights = direction[0], direction[1:]
    v = a[root]
    b = sum_vectors(scale(p, w) for p, w in zip(a, weights, strict=True))
    term1 = [symmetric_form(p, p) for p in a]
    term2 = symmetric_form(v, v)
    term3 = symmetric_form(v, b)
    square = dot(weights, weights)
    return tuple(tuple(
        z*z*sum(M[i][j] for M in term1) + (square - Fraction(2, 9)*z*z)*term2[i][j]
        + 2*z*term3[i][j] for j in range(3)) for i in range(3))


def spectral_envelope(matrix):
    bounds = [tuple(Interval.coerce(x) for x in row) for row in matrix]
    mid = [tuple((x.upper + x.lower) / 2 for x in row) for row in bounds]
    error = max(sum((x.upper - x.lower) / 2 for x in row) for row in bounds)
    # For a symmetric matrix its largest absolute row sum bounds the
    # operator norm. The midpoint plus error*I dominates every realization.
    return tuple(tuple(x + (error if i == j else 0) for j, x in enumerate(row))
                 for i, row in enumerate(mid))


def verify_certificate(a, adjacency, root, proof):
    def visit(node, matrices, remaining, parents):
        if isinstance(node, list):
            assert len(node) == len(matrices)
            assert all(type(w) is int and w >= 0 for w in node)
            D = tuple(tuple(-sum(w*M[i][j] for w, M in zip(node, matrices, strict=True))
                            for j in range(3)) for i in range(3))
            assert D[0][0].lower > 0
            assert (D[0][0]*D[1][1] - D[1][0]*D[0][1]).lower > 0
            assert dot(D[0], cross(D[1], D[2])).lower > 0
            return 1
        if "spectral" in node:
            weights = node["spectral"]
            assert len(weights) == len(matrices)
            assert all(type(w) is int and w >= 0 for w in weights)
            envelopes = [spectral_envelope(A) for A in matrices]
            D = [
                [-sum(w * A[i][j] for w, A in zip(weights, envelopes, strict=True))
                 for j in range(3)]
                for i in range(3)
            ]
            assert is_positive_definite(D)
            return 1
        if "cycle" in node:
            start = node["cycle"]
            seen = {start}
            vertex = parents[start]
            while vertex not in seen:
                seen.add(vertex)
                vertex = parents[vertex]
            return 1
        if "energy" in node:
            direction = node["energy"]
            assert len(direction) == len(a) + 1 and all(type(k) is int for k in direction)
            return visit(node["child"], matrices + [energy_form(a, root, direction)], remaining, parents)
        i = node["face"]
        assert i in remaining
        children = node["branches"]
        assert len(children) == len(adjacency[i])
        return sum(
            visit(child, matrices + [symmetric_form(a[i], difference(a[j], a[i]))],
                  remaining - {i}, {**parents, i: j})
            for child, j in zip(children, sorted(adjacency[i]), strict=True)
        )
    return visit(proof, root_forms(a, root), set(range(len(a))) - {root}, {})


def main():
    data = json.loads(Path(__file__).with_name("metric_boxes.json").read_text())
    for case in data:
        a = [tuple(Fraction(t) for t in v) for v in case["normals"]]
        radius = Fraction(case["radius"])
        assert radius > 0
        boxes = [tuple(Interval(x - radius, x + radius) for x in v) for v in a]
        centered_chart = case.get("centered_chart", False)
        assert type(centered_chart) is bool
        centered, adjacency = box_geometry(boxes, centered_chart)
        assert len(a) == len(case["roots"]) == 8
        vertices = primal_vertices(centered)
        threshold = Fraction(case.get("minimum_asymmetry", "11/4"))
        assert threshold >= Fraction(11, 4)
        assert any((-dot(polar, vertex)).lower > threshold
                   for polar in centered for vertex in vertices.values())
        leaves = sum(verify_certificate(centered, adjacency, r, proof)
                     for r, proof in enumerate(case["roots"]))
        chart = "centroid-centered" if centered_chart else "uncentered"
        print(f"{case['name']}: all affine metrics excluded on {chart} radius {radius}, {leaves} exact leaves")


if __name__ == "__main__":
    main()
