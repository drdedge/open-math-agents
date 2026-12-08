"""Exact monostability witnesses for a 20-sided pyramid and a proper frustum."""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Enable assertions.")

# Half the clockwise lateral polar polygon, including both endpoints.
half = [(F(x, 100000), F(y, 100000)) for x, y in [
    (-61653, 7801), (-60212, 19585), (-54424, 37537), (-42111, 55474),
    (-23907, 69348), (-1158, 77235), (24165, 77655), (49612, 69777),
    (71261, 54429), (89711, 30331), (100000, 0)]]
s = tuple((a+b)/2 for a, b in zip(half[0], half[-1]))
vertices = half + [tuple(2*c-a for c, a in zip(s, v)) for v in half[1:-1]]
h = F(1, 1000)
c = (*s, h)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


for i, (x, y) in enumerate(vertices):
    j = (i+1) % len(vertices)
    dx, dy = vertices[j][0]-x, vertices[j][1]-y
    for k, (vx, vy) in enumerate(vertices):
        if k not in (i, j):
            assert dx*(vy-y)-dy*(vx-x) < 0

def cross(a, b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2],
            a[0]*b[1]-a[1]*b[0])


def primal_ring(lam):
    ring = []
    for i, v in enumerate(vertices):
        w = vertices[(i+1) % len(vertices)]
        ax, ay = v[0]-s[0], v[1]-s[1]
        bx, by = w[0]-s[0], w[1]-s[1]
        det = ax*by-ay*bx
        assert det < 0
        x, y = (1-lam)*(by-ay)/det, (1-lam)*(ax-bx)/det
        ring.append((x, y, (lam-s[0]*x-s[1]*y)/h))
    return ring


for ratio in (F(0), F(1, 100)):
    b = 3*(1+ratio+ratio**2+ratio**3)/(1+ratio+ratio**2-3*ratio**3)
    t = 3*(1+ratio+ratio**2+ratio**3)/((1-ratio)*(3+2*ratio+ratio**2))
    lo, hi = -1/b, 1/t
    assert (1-hi)/(1-lo) == ratio
    # In coordinates (X, lambda=c dot x), lateral slices are (1-lambda)
    # times the centrally symmetric polar of conv(vertices-s).
    def primitive(lam):
        return lam**2/2 - 2*lam**3/3 + lam**4/4
    assert primitive(hi) == primitive(lo)  # mean lambda is zero

    normals = [(*v, h) for v in vertices] + [tuple(-b*a for a in c)]
    if ratio:
        normals.append(tuple(t*a for a in c))
    # Independent primal replay from exact supporting-plane intersections.
    lower, upper = primal_ring(lo), primal_ring(hi)
    rings = [lower, upper] if ratio else [lower]
    corners = lower + (upper if ratio else upper[:1])
    assert len(set(corners)) == len(corners)
    for ring in rings:
        for i, point in enumerate(ring):
            opposite = ring[(i+10) % 20]
            assert all(point[j]+opposite[j] == ring[0][j]+ring[10][j]
                       for j in range(3))
    faces = []
    for i in range(20):
        j = (i-1) % 20
        faces.append([lower[j], lower[i], upper[i]] +
                     ([upper[j]] if ratio else []))
    faces.append(lower)
    if ratio:
        faces.append(upper)
    moment = [F(0)]*3
    total = F(0)
    for a, face in zip(normals, faces):
        assert all(dot(a, v) <= 1 for v in corners)
        assert {v for v in corners if dot(a, v) == 1} == set(face)
        for i in range(1, len(face)-1):
            tri = [face[0], face[i], face[i+1]]
            weight = abs(dot(tri[0], cross(tri[1], tri[2])))
            assert weight > 0  # six times the volume with vertex at the origin
            total += weight
            for j in range(3):
                moment[j] += weight*sum(v[j] for v in tri)
    assert total > 0 and moment == [0, 0, 0]

    slacks = [max(dot(a, other)-dot(a, a) for j, other in enumerate(normals)
                  if j != i) for i, a in enumerate(normals)]
    assert [i for i, v in enumerate(slacks) if v < 0] == [10]
    assert all(slacks[i] > 0 for i in range(len(slacks)) if i != 10)
    print(f'cap ratio {ratio}, {len(normals)} facets, unique stable facet 10, '
          f'minimum absolute slack {min(map(abs, slacks))}')
