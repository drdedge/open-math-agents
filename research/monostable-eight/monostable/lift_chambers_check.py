"""Check linear Farkas certificates for lifts of one fixed planar projection."""

from functools import cache
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

from facet_balance import multipliers
from lift_check import dot


DENOMINATOR = 10**9
NORMALS = (
    (1000000000, 0), (598790554, 490133070), (207513989, 620889588),
    (-123332250, 546160639), (-332244171, 344865366), (-395850866, 105021522),
    (-319268975, -112406194), (265435392, -441553445),
)
ORDER = (7, 0, 1, 2, 3, 4, 5, 6)
HEIGHT_BASIS = [tuple([1] + [int(i == j) for j in range(3, 8)]) for i in range(8)]


def difference(a, b):
    return tuple(x-y for x, y in zip(a, b, strict=True))


@cache
def triangulations(polygon):
    if len(polygon) < 3:
        return ((),)
    return tuple(tuple(sorted(((polygon[0], polygon[k], polygon[-1]), *left, *right)))
                 for k in range(1, len(polygon)-1)
                 for left in triangulations(polygon[:k+1])
                 for right in triangulations(polygon[k:]))


def triangle_forms(triangle):
    i, j, k = triangle
    a = difference(NORMALS[j], NORMALS[i])
    b = difference(NORMALS[k], NORMALS[i])
    s = difference(HEIGHT_BASIS[j], HEIGHT_BASIS[i])
    t = difference(HEIGHT_BASIS[k], HEIGHT_BASIS[i])
    x = tuple(a[1]*q - b[1]*p for p, q in zip(s, t, strict=True))
    y = tuple(b[0]*p - a[0]*q for p, q in zip(s, t, strict=True))
    z = a[0]*b[1] - a[1]*b[0]
    assert z > 0
    values = [tuple(px*u + py*v + z*h for u, v, h in zip(x, y, h_row, strict=True))
              for (px, py), h_row in zip(NORMALS, HEIGHT_BASIS, strict=True)]
    determinant = values[i]
    assert values[j] == values[k] == determinant
    return determinant, values


def triangle_rows(triangle):
    determinant, values = triangle_forms(triangle)
    other = [v for l, v in enumerate(values) if l not in triangle]
    return [tuple(-u for u in determinant), *(difference(v, determinant) for v in other),
            *(tuple(-w-3*d for w, d in zip(v, determinant, strict=True)) for v in other)]


def section_points():
    points = []
    for i, j in zip(ORDER, ORDER[1:]+ORDER[:1], strict=True):
        a, b = NORMALS[i], NORMALS[j]
        determinant = a[0]*b[1] - a[1]*b[0]
        assert determinant > 0
        points.append((Fraction(b[1]-a[1], determinant), Fraction(a[0]-b[0], determinant)))
        assert all(dot(p, points[-1]) <= 1 for p in NORMALS)
    return points


def cap_rows(triangle, pairs):
    determinant, values = triangle_forms(triangle)
    for i,j,first,second in pairs:
        yield tuple(y-3*x-first*d for x,y,d in zip(values[i], values[j], determinant, strict=True))
        yield tuple(-x-y-second*d for x,y,d in zip(values[i], values[j], determinant, strict=True))


def chambers(with_cap=False):
    boundary = {tuple(sorted(e)) for e in zip(ORDER, ORDER[1:]+ORDER[:1], strict=True)}
    for i, j in zip(ORDER, ORDER[1:]+ORDER[:1], strict=True):
        edge = difference(NORMALS[j], NORMALS[i])
        for k in range(8):
            if k not in (i, j):
                w = difference(NORMALS[k], NORMALS[i])
                assert edge[0]*w[1] - edge[1]*w[0] > 0
    meshes = triangulations(ORDER)
    diagonals = [{tuple(sorted(e)) for t in mesh for e in combinations(t, 2)} - boundary
                 for mesh in meshes]
    rows = {t: triangle_rows(t) for mesh in meshes for t in mesh}
    negative_rows = {t: [tuple(-x for x in row) for row in rr] for t, rr in rows.items()}
    if with_cap:
        points = section_points()
        pairs = []
        for i, a in enumerate(NORMALS):
            for j, b in enumerate(NORMALS):
                if i == j:
                    continue
                forward = tuple(y-3*x for x,y in zip(a,b,strict=True))
                backward = tuple(-x-y for x,y in zip(a,b,strict=True))
                pairs.append((i,j,12-max(dot(backward,p) for p in points),
                              12-max(dot(forward,p) for p in points)))
        cap = {t: list(cap_rows(t, pairs)) for t in rows}
        negative_cap = {t: [tuple(-x for x in row) for row in rr] for t, rr in cap.items()}
    for i, j in combinations(range(len(meshes)), 2):
        if diagonals[i] & diagonals[j]:
            continue
        matrix = [row for t in meshes[i] for row in rows[t]]
        matrix.extend(row for t in meshes[j] for row in negative_rows[t])
        if with_cap:
            matrix.extend(row for t in meshes[i] for row in cap[t])
            matrix.extend(row for t in meshes[j] for row in negative_cap[t])
        yield (i, j), matrix


RIGHT = [-1, *([0]*10)] * 12


def verify_certificate(matrix, support):
    assert len(set(support)) == len(support) and 1 <= len(support) <= 7
    assert all(type(k) is int and 0 <= k < len(matrix) for k in support)
    selected = [(*matrix[k], RIGHT[k] if k < len(RIGHT) else 0) for k in support]
    target = [0, 0, 0, 0, 0, 0, -1]
    columns = list(zip(*selected, strict=True))
    weights = multipliers([(*col, rhs) for col, rhs in zip(columns, target, strict=True)])
    assert all(w >= 0 for w in weights)
    assert [dot(weights, col) for col in columns] == target
    return weights


def robust_radius(weight_sum):
    def area(i, j, k):
        a = difference(NORMALS[j], NORMALS[i])
        b = difference(NORMALS[k], NORMALS[i])
        return Fraction(abs(a[0]*b[1] - a[1]*b[0]), DENOMINATOR**2)

    smallest_area = min(area(*t) for t in combinations(range(8), 3))
    assert smallest_area > 0
    vertical_extent = 4 + 288 / area(0, 1, 2)
    determinant_bound = smallest_area / (2 * vertical_extent)
    section_extent = DENOMINATOR * max(sum(abs(x) for x in p) for p in section_points())
    # With the five residual heights and the common shift in [-1,1], a
    # coordinate perturbation of size r changes D and A_l by at most 96r.
    # Scale each fixed section point by 1/(1+r*section_extent) in the cap rows.
    cap_change = 384 + 96*(12+6*section_extent) + 72*section_extent*(4+6*section_extent)
    bound = min(Fraction(1, 2), smallest_area/48, determinant_bound/(2*cap_change*weight_sum))
    radius = Fraction(1)
    while radius > bound:
        radius /= 10
    return radius


def main():
    root = Path(__file__).resolve().parent
    base = json.loads((root / "lift_chambers_certificates.json").read_text())
    cap = json.loads((root / "lift_chambers_cap_certificates.json").read_text())
    entries = base + cap
    certificates = {(i, j): support for i, j, support in entries}
    assert len(certificates) == len(entries) == 2436
    count = 0
    largest_weight_sum = 0
    for identifiers, matrix in chambers(with_cap=True):
        count += 1
        weights = verify_certificate(matrix, certificates.pop(identifiers))
        largest_weight_sum = max(largest_weight_sum, sum(weights))
    assert not certificates and count == len(entries)
    print(f"All {count} lift chambers excluded exactly: {len(base)} by factor-three, {len(cap)} by cap bounds")
    print(f"The certificates exclude every lift of the planar coordinate box of radius {robust_radius(largest_weight_sum)}")


if __name__ == "__main__":
    main()
