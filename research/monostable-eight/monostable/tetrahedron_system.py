"""Exact eight-face feasibility in a bounded affine chart of the primal solid."""

import argparse
from itertools import combinations

from centroid_system import add, boundary_cycles, coordinates, determinant, dot, expression, times
from divergence_check import indexed_triangles
from topology_reduce import enumerations, tetrahedron_representatives

DISTANCE_POPULATIONS = {
    5: (1, 2, 2, 1, 1, 1),
    6: (1, 2, 1, 1, 1, 1, 1),
    7: (1, 1, 1, 1, 1, 1, 1, 1),
}


def subtract(a, b):
    return expression("-", [a, b])


def edge_coefficients(faces, vertices, normals, declare, require):
    cycles = boundary_cycles(faces, 8)
    coefficients = {}
    for i, cycle in enumerate(cycles):
        for u, v in zip(cycle, cycle[1:] + cycle[:1], strict=True):
            edge = tuple(sorted((u, v)))
            if edge in coefficients:
                continue
            j, = (set(faces[u]) & set(faces[v])) - {i}
            coefficient = declare(f"edge{edge[0]}_{edge[1]}")
            coefficients[edge] = coefficient
            for k in range(3):
                p, q = (k + 1) % 3, (k + 2) % 3
                cross = subtract(times(normals[i][p], normals[j][q]),
                                 times(normals[i][q], normals[j][p]))
                require(f"(= {subtract(vertices[v][k], vertices[u][k])} (* {coefficient} {cross}))")
    assert len(coefficients) == 18
    require(expression("or", (expression("and", (f"({sign} {c} 0)" for c in coefficients.values()))
                              for sign in (">", "<"))))
    return coefficients


def tetrahedron_system(faces, tetrahedron, geometry_only=False, height=None, stable_face=None,
                       edge_volumes=False):
    n = 8
    assert tetrahedron == tuple(sorted(set(tetrahedron))) and len(tetrahedron) == 4
    output = ["(set-logic QF_NRA)"]

    def require(statement):
        output.append(f"(assert {statement})")

    def define(name, value):
        output.append(f"(define-fun {name} () Real {value})")
        return name

    def declare(name):
        output.append(f"(declare-fun {name} () Real)")
        return name

    vertices = []
    for j in range(len(faces)):
        if j in tetrahedron:
            corner = tetrahedron.index(j)
            vertex = tuple("1" if corner == k else "0" for k in range(1, 4))
        else:
            vertex = coordinates(f"v{j}_", 1, output)[0]
            for barycentric in (*vertex, subtract("1", add(*vertex))):
                require(f"(and (<= (- 1) {barycentric}) (<= {barycentric} 1))")
        vertices.append(vertex)

    normals = []
    slacks = []
    values_at_vertices = []
    shape_variables = 0
    centroid = coordinates("c", 1, output)[0]
    for i in range(n):
        positive = [k for k, j in enumerate(tetrahedron) if i not in faces[j]]
        assert positive
        corner_values = ["0"] * 4
        free = [f"s{i}_{k}" for k in positive[:-1]]
        shape_variables += len(free)
        for k, name in zip(positive, free):
            output.append(f"(declare-fun {name} () Real)")
            require(f"(> {name} 0)")
            corner_values[k] = name
        last = "1" if not free else define(f"s{i}_{positive[-1]}", subtract("1", add(*free)))
        require(f"(> {last} 0)")
        corner_values[positive[-1]] = last
        h = corner_values[0]
        normal = tuple(define(f"n{i}_{k}", subtract(h, corner_values[k + 1])) for k in range(3))
        normals.append(normal)
        slack = define(f"d{i}", subtract(h, dot(normal, centroid)))
        slacks.append(slack)
        require(f"(and (<= (/ 1 92) {slack}) (<= {slack} 1))")
        values = [define(f"t{i}_{j}", subtract(h, dot(normal, v))) for j, v in enumerate(vertices)]
        values_at_vertices.append(values)
        for j, value in enumerate(values):
            sign = "=" if i in faces[j] else ">"
            require(f"({sign} {value} 0)")
    assert shape_variables == 12
    for triple in faces:
        require(f"(distinct {determinant(*(normals[i] for i in triple))} 0)")

    origin = "(/ 1 4)"
    relative = [tuple(subtract(c, origin) for c in v) for v in vertices]
    if edge_volumes:
        coefficients = edge_coefficients(faces, vertices, normals, declare, require)
    volumes = []
    facet_volumes = [[] for _ in range(n)]
    for t, (i, indices) in enumerate(indexed_triangles(faces, n)):
        if edge_volumes:
            apex, u, v = indices
            edge = tuple(sorted((u, v)))
            j, = (set(faces[u]) & set(faces[v])) - {i}
            volume = declare(f"w{t}")
            gap = values_at_vertices[j][apex]
            require(f"(= (* 4 {volume}) (* {coefficients[edge]} {gap}))")
        else:
            volume = define(f"w{t}", determinant(*(relative[j] for j in indices)))
        volumes.append((volume, indices))
        facet_volumes[i].append(volume)
    # The facet cycles are coherently oriented. The global sign of their
    # cone determinants cancels between the first moment and the volume.
    total = define("volume6", add(*(w for w, _ in volumes)))
    require(f"(or (and (<= 1 {total}) (<= {total} 23)) "
            f"(and (<= (- 23) {total}) (<= {total} (- 1))))")
    for i, cone in enumerate(facet_volumes):
        centered_volume = times("16", slacks[i], add(*cone))
        require(f"(ite (> {total} 0) (<= {centered_volume} {total}) (>= {centered_volume} {total}))")
    for k, c in enumerate(centroid):
        vertices_sum = [add(origin, *(vertices[j][k] for j in ids)) for _, ids in volumes]
        moment = add(*(times(w, s) for (w, _), s in zip(volumes, vertices_sum, strict=True)))
        require(f"(= (* 4 {total} {c}) {moment})")
    if geometry_only:
        return output

    def high_asymmetry(i, threshold):
        numerator, denominator = threshold
        return expression("or", (f"(> (* {denominator} {v}) (* {numerator} {slacks[i]}))"
                                 for v in values_at_vertices[i]))

    threshold = (19, 5) if height in (5, 7) else (15, 4)
    require(expression("or", (high_asymmetry(i, threshold) for i in range(n))))
    for i, row in enumerate(values_at_vertices):
        for v in row:
            require(f"(<= {v} (* 4 {slacks[i]}))")

    metric = (("g00", "g01", "g02"), ("g01", "g11", "g12"), ("g02", "g12", "g22"))
    for entry in ("g00", "g01", "g02", "g11", "g12", "g22"):
        output.append(f"(declare-fun {entry} () Real)")
    require("(= (+ g00 g11 g22) 1)")
    require("(> g00 0)")
    require("(> (- (* g00 g11) (* g01 g01)) 0)")
    require(f"(> {determinant(*metric)} 0)")
    for i, normal in enumerate(normals):
        image = tuple(dot(row, normal) for row in metric)
        for j in range(i, n):
            define(f"b{i}_{j}", dot(image, normals[j]))

    edges = {edge for triple in faces for edge in combinations(triple, 2)}

    def blocker(i, j):
        common = f"b{min(i, j)}_{max(i, j)}"
        return f"(> (* {slacks[i]} {common}) (* {slacks[j]} b{i}_{i}))"

    if height is not None:
        levels = [f"level{i}" for i in range(n)]
        for level in levels:
            output.append(f"(declare-fun {level} () Real)")
            require(expression("or", (f"(= {level} {d})" for d in range(height + 1))))
        for d, count in enumerate(DISTANCE_POPULATIONS[height]):
            total = add(*(f"(ite (= {level} {d}) 1 0)" for level in levels))
            require(f"(= {total} {count})")
        for i in range(n):
            preceding = [expression("and", (f"(= {levels[i]} (+ 1 {levels[j]}))", blocker(i, j)))
                         for j in range(n) if j != i]
            require(expression("or", (f"(= {levels[i]} 0)", *preceding)))
            for j in range(n):
                if i != j:
                    require(f"(=> {blocker(i, j)} (<= {levels[i]} (+ 1 {levels[j]})))")
        require(expression("or", (expression("and", (f"(<= {levels[i]} {height - 5})",
                                                      high_asymmetry(i, (15, 4))))
                                  for i in range(n))))

    alternatives = []
    for root in range(n) if stable_face is None else (stable_face,):
        rows = []
        if height is not None:
            rows.append(f"(= {levels[root]} 0)")
        for i in range(n):
            if i == root:
                continue
            rows.append(f"(< (* 100 {slacks[root]} {slacks[root]} b{i}_{i}) "
                        f"(* 99 {slacks[i]} {slacks[i]} b{root}_{root}))")
            rows.append(expression("or", (blocker(i, j) for j in range(n)
                                          if (min(i, j), max(i, j)) in edges)))
        alternatives.append(expression("and", rows))
    require(expression("or", alternatives))
    return output


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--type", type=int, choices=range(1, 15))
    parser.add_argument("--chart", type=int, help="One-based tetrahedron index within the type")
    parser.add_argument("--geometry-only", action="store_true")
    parser.add_argument("--height", type=int, choices=tuple(DISTANCE_POPULATIONS))
    parser.add_argument("--root", type=int, choices=range(8))
    parser.add_argument("--edge-volumes", action="store_true",
                        help="derive cone volumes from shared edge lengths and facet slacks")
    args = parser.parse_args()
    n, types = list(enumerations(8))[-1]
    if args.type is None or args.chart is None:
        for i, faces in enumerate(types, 1):
            if args.type is None or args.type == i:
                charts = list(tetrahedron_representatives(faces, n))
                print(f"Type {i}: {len(charts)} tetrahedron charts")
        return
    faces = types[args.type - 1]
    charts = list(tetrahedron_representatives(faces, n))
    if not 1 <= args.chart <= len(charts):
        parser.error(f"chart must be between 1 and {len(charts)}")
    for line in tetrahedron_system(faces, charts[args.chart - 1], args.geometry_only,
                                   args.height, args.root, args.edge_volumes):
        print(line)
    print("(check-sat)")


if __name__ == "__main__":
    main()
