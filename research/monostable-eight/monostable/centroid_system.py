"""Write an exact polynomial feasibility system for a simple eight-face solid."""

import argparse
from itertools import combinations

from root_gap_check import ROOT_NORM_GAP
from separation_check import MINIMUM_NORM, PAIR_SEPARATION
from topology_reduce import cycle_link, enumerations


def expression(operator, terms):
    terms = list(terms)
    if len(terms) == 1 and operator in ("+", "*", "or", "and"):
        return terms[0]
    return "(" + " ".join([operator, *terms]) + ")"


def add(*terms):
    return expression("+", terms)


def times(*terms):
    return expression("*", terms)


def rational(value):
    return f"(/ {value.numerator} {value.denominator})"


def dot(a, b):
    return add(*(times(x, y) for x, y in zip(a, b, strict=True)))


def determinant(a, b, c):
    return add(*(
        times(a[i], expression("-", [times(b[(i + 1) % 3], c[(i + 2) % 3]),
                                       times(b[(i + 2) % 3], c[(i + 1) % 3])]))
        for i in range(3)
    ))


def coordinates(prefix, n, output):
    vectors = [tuple(f"{prefix}{i}_{j}" for j in range(3)) for i in range(n)]
    for vector in vectors:
        for x in vector:
            output.append(f"(declare-fun {x} () Real)")
    return vectors


def boundary_cycles(faces, n):
    face_index = {t: j for j, t in enumerate(faces)}
    cycles = []
    for i in range(n):
        link = cycle_link(faces, i)
        cycles.append([
            face_index[tuple(sorted((i, link[k], link[(k + 1) % len(link)])))]
            for k in range(len(link))
        ])

    oriented = {0: cycles[0]}
    pending = [0]
    while pending:
        i = pending.pop()
        a = oriented[i]
        directions = set(zip(a, a[1:] + a[:1], strict=True))
        for j, b in enumerate(cycles):
            if i == j:
                continue
            shared = [edge for edge in zip(b, b[1:] + b[:1], strict=True)
                      if edge in directions or edge[::-1] in directions]
            if not shared:
                continue
            assert len(shared) == 1
            opposite = list(reversed(b)) if shared[0] in directions else b
            if j in oriented:
                assert oriented[j] == opposite
            else:
                oriented[j] = opposite
                pending.append(j)
    assert len(oriented) == n
    return [oriented[i] for i in range(n)]


def exact_system(faces, root=None, monostable=True, relax_volume=False, apex_case=None,
                 deep_blocker=False, tree_height=None, moment_divergence=False,
                 separation=False, width_cuts=False, pair_removal=False):
    n = 8
    out = ["(set-logic QF_NRA)"]
    a = coordinates("a", n, out)
    v = coordinates("v", len(faces), out)

    def require(condition):
        out.append(f"(assert {condition})")

    def define(name, value):
        out.append(f"(define-fun {name} () Real {value})")

    def width_bounds(negative, positive, squared_direction):
        width = add(negative, positive)
        skew = f"(- {negative} {positive})"
        lower = add(times("3", negative, negative), times("(- 2)", negative, positive),
                    times("3", positive, positive))
        upper = f"(- (* 5 {width} {width}) (* 11 {skew} {skew}))"
        require(f"(<= {lower} (* 24 {squared_direction}))")
        require(f"(<= (* 36 {squared_direction}) {upper})")

    weights = [f"q{i}" for i in range(n)]
    for q in weights:
        out.append(f"(declare-fun {q} () Real)")
        require(f"(> {q} 0)")
    require(f"(= {add(*weights)} 1)")
    for k in range(3):
        require(f"(= {add(*(times(q, b[k]) for q, b in zip(weights, a, strict=True)))} 0)")
    for b in a:
        require(f"(<= {dot(b, b)} 1)")
    # The gauge leaves a reflection free to match the chosen boundary orientation.
    if apex_case is None:
        require("(and (> a0_0 0) (= a0_1 0) (= a0_2 0) (>= a1_1 0) (= a1_2 0))")
    else:
        apex, opposite = apex_case
        assert opposite not in faces[apex]
        require(f"(and (= v{apex}_0 0) (= v{apex}_1 0) (> v{apex}_2 (/ 11 4)))")
        require(f"(and (>= a{opposite}_0 0) (= a{opposite}_1 0))")
        define("oppositeProjection", dot(a[opposite], v[apex]))
        require("(< oppositeProjection (- (/ 11 4)))")
        for vertex in v:
            require(f"(>= {dot(a[opposite], vertex)} oppositeProjection)")

    face_index = {t: j for j, t in enumerate(faces)}
    for j, triangle in enumerate(faces):
        require(f"(<= {dot(v[j], v[j])} 9)")
        require(f"(distinct {determinant(*(a[i] for i in triangle))} 0)")
        for i in range(n):
            comparison = "=" if i in triangle else "<"
            require(f"({comparison} {dot(a[i], v[j])} 1)")

    if width_cuts:
        for a_vertex, b_vertex in combinations(v, 2):
            difference = tuple(f"(- {x} {y})" for x, y in zip(a_vertex, b_vertex, strict=True))
            require(f"(<= {dot(difference, difference)} 24)")
        for i, normal in enumerate(a):
            negative = f"negativeSupport{i}"
            out.append(f"(declare-fun {negative} () Real)")
            require(f"(and (<= (/ 1 3) {negative}) (<= {negative} 3))")
            coordinates_on_normal = [dot(normal, vertex) for vertex in v]
            for position in coordinates_on_normal:
                require(f"(>= {position} (- {negative}))")
            require(expression("or", (f"(= {position} (- {negative}))" for position in coordinates_on_normal)))
            width_bounds(negative, "1", dot(normal, normal))
        for k in range(3):
            negative = f"axisNegative{k}"
            positive = f"axisPositive{k}"
            out.extend(f"(declare-fun {name} () Real)" for name in (negative, positive))
            require(f"(and (> {negative} 0) (> {positive} 0) "
                    f"(<= {negative} (* 3 {positive})) (<= {positive} (* 3 {negative})))")
            for vertex in v:
                require(f"(and (<= (- {negative}) {vertex[k]}) (<= {vertex[k]} {positive}))")
            require(expression("or", (f"(= {vertex[k]} (- {negative}))" for vertex in v)))
            require(expression("or", (f"(= {vertex[k]} {positive})" for vertex in v)))
            width_bounds(negative, positive, "1")
        if not pair_removal:
            for p, q in combinations(a, 2):
                normal_sum = tuple(add(x, y) for x, y in zip(p, q, strict=True))
                mixed_covariance = times("3", dot(p, q))
                for vertex in v:
                    require(f"(>= {add('3', mixed_covariance, dot(normal_sum, vertex))} 0)")
        if apex_case is not None:
            apex, opposite = apex_case
            unavailable = set(faces[apex]) | {opposite}
            eligible = [j for j, incident in enumerate(faces) if set(incident) - unavailable]
            tilted_weights = [f"tilted{j}" for j in eligible]
            for weight in tilted_weights:
                out.append(f"(declare-fun {weight} () Real)")
                require(f"(>= {weight} 0)")
            require(f"(= {add(*tilted_weights)} (+ 3 oppositeProjection))")
            for k in range(3):
                moment = add(*(times(weight, v[j][k]) for weight, j in zip(tilted_weights, eligible, strict=True)))
                require(f"(= {moment} (- (+ {v[apex][k]} (* 3 {a[opposite][k]}))))")

    if pair_removal:
        for i, j in combinations(range(n), 2):
            remaining = [k for k in range(n) if k not in (i, j)]
            coefficients = [f"omit{i}_{j}_{k}" for k in remaining]
            for name in coefficients:
                out.append(f"(declare-fun {name} () Real)")
                require(f"(>= {name} 0)")
            require(f"(= {add(*coefficients)} (+ 3 (* 3 {dot(a[i], a[j])})))")
            for axis in range(3):
                terms = [times(name, a[k][axis]) for k, name in zip(remaining, coefficients, strict=True)]
                require(f"(= {add(*terms, a[i][axis], a[j][axis])} 0)")

    tetrahedra = []
    facet_cones = []
    for incident in boundary_cycles(faces, n):
        start = len(tetrahedra)
        for j, k in zip(incident[1:-1], incident[2:], strict=True):
            tetrahedra.append((incident[0], j, k))
        facet_cones.append(range(start, len(tetrahedra)))

    volumes = [f"w{t}" for t in range(len(tetrahedra))]
    for volume, indices in zip(volumes, tetrahedra, strict=True):
        out.append(f"(declare-fun {volume} () Real)")
        require(f"(> {volume} 0)")
        if not relax_volume:
            value = determinant(*(v[i] for i in indices))
            require(f"(= {volume} {value})")
    define("weight", add(*volumes))
    if relax_volume:
        require("(= weight 1)")
    for cone in facet_cones:
        require(f"(<= (* 4 {add(*(volumes[t] for t in cone))}) weight)")
    sums = [
        tuple(add(*(v[i][axis] for i in indices)) for axis in range(3))
        for indices in tetrahedra
    ]

    def triangle_second(t, j, k):
        return add(times(sums[t][j], sums[t][k]),
                   *(times(v[i][j], v[i][k]) for i in tetrahedra[t]))

    for axis in range(3):
        first_moment = add(*(times(volume, s[axis]) for volume, s in zip(volumes, sums, strict=True)))
        require(f"(= {first_moment} 0)")

    if relax_volume:
        for k in range(3):
            flux = add(*(times(a[i][k], add(*(volumes[t] for t in cone)))
                         for i, cone in enumerate(facet_cones)))
            require(f"(= {flux} 0)")
            for l in range(3):
                moment = add(*(times(a[i][k], volumes[t], sums[t][l])
                               for i, cone in enumerate(facet_cones) for t in cone))
                expected = "weight" if k == l else "0"
                require(f"(= {moment} {expected})")
            if moment_divergence:
                for j in range(3):
                    for l in range(j, 3):
                        flux = add(*(times(a[i][k], volumes[t], triangle_second(t, j, l))
                                     for i, cone in enumerate(facet_cones) for t in cone))
                        require(f"(= {flux} 0)")

        # A uniform facet centroid c obeys (3c - u)/2 in the facet
        # for every facet vertex u, by the two-dimensional centroid bound.
        for i, incident in enumerate(boundary_cycles(faces, n)):
            cone = facet_cones[i]
            cone_volume = add(*(volumes[t] for t in cone))
            for j in range(n):
                if j == i:
                    continue
                moment = add(*(times(volumes[t], dot(a[j], sums[t])) for t in cone))
                for k in incident:
                    bound = times(cone_volume, add("2", dot(a[j], v[k])))
                    require(f"(<= {moment} {bound})")

    if apex_case is not None:
        apex, opposite = apex_case
        terms = []
        apex_cones = []
        substantial = []
        for i, incident in enumerate(boundary_cycles(faces, n)):
            if i in faces[apex]:
                continue
            name = f"gap{i}"
            out.append(f"(declare-fun {name} () Real)")
            for j in incident:
                require(f"(>= {name} (- 1 {dot(a[opposite], v[j])}))")
            cone_volume = add(*(volumes[t] for t in facet_cones[i]))
            apex_height = expression("-", ["1", dot(a[i], v[apex])])
            apex_volume = times(cone_volume, apex_height)
            apex_cones.append(apex_volume)
            terms.append(times(apex_volume, name))
            substantial.append(
                f"(and (>= (* 5 {apex_volume}) weight) "
                f"(< (* 3 {name}) (- 1 oppositeProjection)))"
            )
        require(f"(= {add(*apex_cones)} weight)")
        require(f"(<= {add(*terms)} (* weight (+ 3 oppositeProjection)))")
        require(expression("or", substantial))

    for b in range(3):
        for c in range(b, 3):
            moment_terms = [times(volume, triangle_second(t, b, c)) for t, volume in enumerate(volumes)]
            expected = "(* 12 weight)" if b == c else "0"
            require(f"(= {add(*moment_terms)} {expected})")

    if not monostable:
        return out

    metric = (("g00", "g01", "g02"), ("g01", "g11", "g12"), ("g02", "g12", "g22"))
    for entries in ("g00", "g01", "g02", "g11", "g12", "g22"):
        out.append(f"(declare-fun {entries} () Real)")
    require("(= (+ g00 g11 g22) 1)")
    require("(> g00 0)")
    require("(> (- (* g00 g11) (* g01 g01)) 0)")
    require(f"(> {determinant(*metric)} 0)")
    for i in range(n):
        images = tuple(dot(row, a[i]) for row in metric)
        for j in range(i, n):
            define(f"b{i}_{j}", dot(images, a[j]))

    def gram(i, j):
        return f"b{min(i,j)}_{max(i,j)}"

    def blocker(i, j, comparison):
        return f"({comparison} {gram(i, j)} {gram(i, i)})"

    edges = set(edge for t in faces for edge in combinations(t, 2))
    roots = range(n) if root is None else (root,)
    alternatives = []
    for i in roots:
        stable = [blocker(i, j, "<") for j in range(n) if j != i]
        unstable = [
            expression("or", (blocker(j, k, ">") for k in range(n) if (min(j,k), max(j,k)) in edges))
            for j in range(n) if j != i
        ]
        if separation:
            squared_root = gram(i, i)
            gap = times(squared_root, rational(PAIR_SEPARATION**2))
            smallest = times(squared_root, rational(MINIMUM_NORM**2))
            for j in range(n):
                unstable.append(f"(> {gram(j,j)} {smallest})")
                if j != i:
                    upper = times(rational(1 - ROOT_NORM_GAP), squared_root)
                    unstable.append(f"(< {gram(j,j)} {upper})")
                    stable.append(f"(< (* 2 {gram(i,j)}) {times(rational(2 - ROOT_NORM_GAP), squared_root)})")
            for j, k in combinations(range(n), 2):
                distance = f"(- (+ {gram(j,j)} {gram(k,k)}) (* 2 {gram(j,k)}))"
                unstable.append(f"(> {distance} {gap})")
            # In the plane perpendicular to the root, the residual energy
            # is at least 2/9 of the squared root norm.
            perpendicular = add(*(f"(- (* {squared_root} {gram(j,j)}) (* {gram(i,j)} {gram(i,j)}))"
                                  for j in range(n)))
            unstable.append(f"(>= (* 9 {perpendicular}) (* 2 {squared_root} {squared_root}))")
        if deep_blocker or tree_height is not None:
            def reachable(depth, j):
                return f"reachable_{i}_{depth}_{j}"

            max_depth = tree_height if tree_height is not None else (4 if apex_case is None else 6)
            for depth in range(max_depth + 1):
                for j in range(n):
                    if j == i:
                        condition = "true"
                    elif depth == 0:
                        condition = "false"
                    else:
                        condition = expression("or", [
                            reachable(depth - 1, j),
                            *(expression("and", [blocker(j, k, ">"), reachable(depth - 1, k)])
                              for k in range(n) if k != j),
                        ])
                    out.append(f"(define-fun {reachable(depth, j)} () Bool {condition})")
            unstable.append(expression("or", (f"(not {reachable(4, j)})" for j in range(n))))
            if tree_height is not None:
                populations = {
                    5: (1, 3, 5, 6, 7, 8),
                    6: (1, 3, 4, 5, 6, 7, 8),
                    7: (1, 2, 3, 4, 5, 6, 7, 8),
                }
                for depth, total in enumerate(populations[tree_height]):
                    cardinality = add(*(f"(ite {reachable(depth, j)} 1 0)" for j in range(n)))
                    unstable.append(f"(= {cardinality} {total})")
            if apex_case is not None:
                _, opposite = apex_case
                if tree_height is None:
                    all_five = expression("and", (reachable(5, j) for j in range(n)))
                    all_six = expression("and", (reachable(6, j) for j in range(n)))
                    unstable.append(expression("or", [
                        expression("and", [all_five, reachable(0, opposite)]),
                        expression("and", [f"(not {all_five})", all_six, reachable(1, opposite)]),
                        expression("and", [f"(not {all_six})", reachable(2, opposite)]),
                    ]))
                else:
                    unstable.append(reachable(tree_height - 5, opposite))
                # Asymmetry three opposite the stable face would make the
                # solid a pyramid whose base is stable.
                unstable.extend(f"(> {dot(a[i], vertex)} (- 3))" for vertex in v)
        alternatives.append(expression("and", [*stable, *unstable]))
    require(expression("or", alternatives))
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("topology", type=int, choices=range(1, 15))
    parser.add_argument("--root", type=int, choices=range(8))
    parser.add_argument("--geometry-only", action="store_true")
    parser.add_argument("--relax-volume", action="store_true",
                        help="allow independent positive tetrahedron weights")
    parser.add_argument("--apex-case", nargs=2, type=int, metavar=("VERTEX", "FACE"),
                        help="restrict to a vertex and its opposing face with high centroid asymmetry")
    parser.add_argument("--deep-blocker", action="store_true",
                        help="require some shortest blocker path to have length at least five")
    parser.add_argument("--tree-height", type=int, choices=(5, 6, 7),
                        help="impose the certified shortest blocker distance profile for this height")
    parser.add_argument("--moment-divergence", action="store_true",
                        help="impose the quadratic flux identities on relaxed volume weights")
    parser.add_argument("--separation", action="store_true",
                        help="add the certified normal separation and the transverse energy bound")
    parser.add_argument("--width-cuts", action="store_true",
                        help="add the certified two-sided variance bounds")
    parser.add_argument("--pair-removal", action="store_true",
                        help="impose the centroid support identities omitting each pair of facets")
    args = parser.parse_args()
    n, types = list(enumerations(8))[-1]
    assert n == 8 and len(types) == 14
    if args.moment_divergence and not args.relax_volume:
        parser.error("--moment-divergence requires --relax-volume")
    faces = types[args.topology - 1]
    if args.apex_case is not None:
        apex, face = args.apex_case
        if not 0 <= apex < len(faces) or not 0 <= face < n or face in faces[apex]:
            parser.error("--apex-case requires a vertex and a face outside its incidence triple")
    print("\n".join(exact_system(faces, args.root,
                                not args.geometry_only, args.relax_volume, args.apex_case,
                                args.deep_blocker, args.tree_height, args.moment_divergence,
                                args.separation, args.width_cuts, args.pair_removal)))
    print("(check-sat)")


if __name__ == "__main__":
    main()
