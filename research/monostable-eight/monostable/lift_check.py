"""Check a full-dimensional obstruction to the blocker-tree relaxation."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations

XY = (
    (1000000, 0),
    (486278, 497862),
    (153780, 583054),
    (-133241, 505182),
    (-316303, 323838),
    (-376792, 108926),
    (-330549, -78909),
    (242262, -427320),
)
HEIGHTS = (0, 0, 100, 36, 100, -72, 47, -100)
PARENTS = (0, 1, 2, 3, 4, 5, 0)
RADIUS = Fraction(1, 10**6)
SEPARATING_DIRECTION = (-100, -81, -74)
APEX = (5, 6, 7)


def add(a, b):
    return tuple(x + y for x, y in zip(a, b, strict=True))


def scale(a, weight):
    return tuple(weight * x for x in a)


def difference(a, b):
    return add(a, scale(b, -1))


def dot(a, b):
    return sum((x * y for x, y in zip(a, b, strict=True)), start=0)


def cross(a, b):
    x, y, z = a
    p, q, r = b
    return y * r - z * q, z * p - x * r, x * q - y * p


def sum_vectors(vectors):
    total = (0, 0, 0)
    for v in vectors:
        total = add(total, v)
    return total


@dataclass(frozen=True)
class Interval:
    lower: Fraction
    upper: Fraction

    @staticmethod
    def coerce(value):
        if isinstance(value, Interval):
            return value
        return Interval(Fraction(value), Fraction(value))

    def __add__(self, other):
        other = self.coerce(other)
        return Interval(self.lower + other.lower, self.upper + other.upper)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.upper, -self.lower)

    def __sub__(self, other):
        return self + -self.coerce(other)

    def __rsub__(self, other):
        return self.coerce(other) + -self

    def __mul__(self, other):
        other = self.coerce(other)
        products = (
            self.lower * other.lower,
            self.lower * other.upper,
            self.upper * other.lower,
            self.upper * other.upper,
        )
        return Interval(min(products), max(products))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.coerce(other)
        assert other.lower > 0 or other.upper < 0
        return self * Interval(1 / other.upper, 1 / other.lower)


def primal_vertices(normals):
    """Get every vertex of a bounded halfspace intersection with simple vertices."""
    vertices = {}
    for indices in combinations(range(len(normals)), 3):
        a, b, c = (normals[i] for i in indices)
        ab, bc, ca = cross(a, b), cross(b, c), cross(c, a)
        denominator = dot(ab, c)
        numerator = sum_vectors((ab, bc, ca))
        point = tuple(x / denominator for x in numerator)
        sides = [dot(point, v) - 1 for i, v in enumerate(normals) if i not in indices]
        if isinstance(denominator, Interval):
            if any(x.lower > 0 for x in sides):
                continue
            assert all(x.upper < 0 for x in sides), ("uncertain vertex", indices)
        else:
            if any(x > 0 for x in sides):
                continue
            assert all(x < 0 for x in sides), ("nonsimple vertex", indices)
        vertices[indices] = point
    return vertices


def verify_bounded_box(normals):
    """Prove a strictly positive dependence among four spanning normals."""
    spanning = [normals[i] for i in (0, 1, 5, 6)]
    for i in range(len(spanning)):
        a, b, c = spanning[:i] + spanning[i + 1:]
        cofactor = (-1)**i * dot(cross(a, b), c)
        assert cofactor.lower > 0


def verify_polar_relaxation(normals, parents=PARENTS):
    """Check all polar facets and every blocker with integer/rational arithmetic."""
    facets = set()
    largest_dimension = False
    for indices in combinations(range(len(normals)), 3):
        a, b, c = (normals[i] for i in indices)
        w = cross(difference(b, a), difference(c, a))
        offset = dot(w, a)
        sides = [dot(w, v) - offset for v in normals]
        if all(value == 0 for value in sides):
            continue
        largest_dimension = True
        if min(sides) < 0 < max(sides):
            continue
        if max(sides) > 0:
            w = scale(w, -1)
            offset = -offset
        assert offset > 0
        assert all(3 * offset + dot(w, v) > 0 for v in normals)
        facets.add(tuple(i for i, s in enumerate(sides) if s == 0))
    assert largest_dimension
    assert len(facets) == 12 and all(len(f) == 3 for f in facets)
    assert set().union(*map(set, facets)) == set(range(len(normals)))

    compressed = [(x, y, z / 10**4) for x, y, z in normals]
    for i, p in enumerate(parents, 1):
        positive = [
            j for j, v in enumerate(compressed)
            if dot(compressed[i], difference(v, compressed[i])) > 0
        ]
        assert positive == [p]
    assert all(dot(compressed[0], difference(v, compressed[0])) < 0
               for v in compressed[1:])
    return facets, compressed


def cone_vertices_condition(vertices):
    """All vertex-apex tetrahedra are strictly separated from the origin."""
    apex = vertices[APEX]
    checked = []
    for face in range(len(XY)):
        if face in APEX:
            continue
        for triple in combinations([v for k, v in vertices.items() if face in k], 3):
            projection = dot(SEPARATING_DIRECTION, sum_vectors((apex, *triple)))
            checked.append(projection.lower)
    assert checked and min(checked) > 100
    return len(checked)


def volume_centroid(vertices):
    """Cone a triangulation of every facet to the interior origin."""
    weight = Fraction(0)
    moment = (0, 0, 0)
    for i in range(len(XY)):
        face = {k: v for k, v in vertices.items() if i in k}
        center = scale(sum_vectors(face.values()), Fraction(1, len(face)))
        for first, second in combinations(face, 2):
            if len(set(first) & set(second)) != 2:
                continue
            a, b = face[first], face[second]
            tetra_weight = abs(dot(center, cross(a, b)))
            assert tetra_weight > 0
            weight += tetra_weight
            moment = add(moment, scale(sum_vectors((a, b, center)), tetra_weight))
    return scale(moment, Fraction(1, 4) / weight)


def stable_faces(normals):
    answer = []
    for i, a in enumerate(normals):
        residual = [dot(a, difference(b, a)) for j, b in enumerate(normals) if j != i]
        if max(residual) < 0:
            answer.append(i)
        else:
            assert max(residual) > 0
    return answer


def main():
    normals = [
        (Fraction(x, 10**6), Fraction(y, 10**6), Fraction(z, 100))
        for (x, y), z in zip(XY, HEIGHTS, strict=True)
    ]
    facets, compressed = verify_polar_relaxation(normals)
    exact_vertices = primal_vertices(normals)
    assert set(exact_vertices) == facets
    g = volume_centroid(exact_vertices)
    assert dot(SEPARATING_DIRECTION, g) > 25

    boxes = [tuple(Interval(x - RADIUS, x + RADIUS) for x in v) for v in normals]
    verify_bounded_box(boxes)
    box_vertices = primal_vertices(boxes)
    assert set(box_vertices) == facets
    checked = cone_vertices_condition(box_vertices)

    # The physical polar is compressed by 10^4 in z, so the primal centroid is
    # scaled by the same factor in z before translating the physical solid.
    physical_centroid = (g[0], g[1], 10**4 * g[2])
    recentered = [scale(a, 1 / (1 - dot(a, physical_centroid))) for a in compressed]
    stable = stable_faces(recentered)
    assert stable == [0, 2, 4, 6, 7]
    print("Full-dimensional relaxation witness with 8 polar vertices")
    print("At the prescribed origin, stable face indices:", stable_faces(compressed))
    print("At the uniform centroid, stable face indices:", stable)
    print(f"Excluded centroid at origin on the entire radius-{RADIUS} box")
    print(f"Checked {checked} possible base triples from the selected apex")


if __name__ == "__main__":
    main()
