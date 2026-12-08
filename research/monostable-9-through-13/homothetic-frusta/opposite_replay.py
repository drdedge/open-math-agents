"""Check the opposite-edge bounds and rational polygon examples."""
from fractions import Fraction as F
from math import factorial


def cosine_product_bound(n):
    # log(cos x) <= -x²/2, pi > 3.14, exp(y) > sum_{k=0}^4 y^k/k!.
    y = F(314, 100)**2 / (2*n)
    return 1 / sum(y**k / factorial(k) for k in range(5))


def det(a, b):
    return a[0]*b[1] - a[1]*b[0]


def minus(a, b):
    return a[0] - b[0], a[1] - b[1]


def cap_test(points, g, max_arc):
    n = len(points)
    edges = list(zip(points, points[1:] + points[:1]))
    area2 = sum(det(a, b) for a, b in edges)
    assert area2 > 0
    centroid = tuple(F(sum((a[j]+b[j])*det(a, b) for a, b in edges),
                       3*area2) for j in (0, 1))
    polar = []
    for a, b in edges:
        dx, dy = minus(b, a)
        assert all(det((dx, dy), minus(p, a)) > 0
                   for p in points if p not in (a, b))
        h = dy*(a[0]-centroid[0]) - dx*(a[1]-centroid[1])
        assert h > 0
        polar.append((dy/h, -dx/h))

    hits = []
    for i, u in enumerate(polar):
        found = set()
        ray = -u[0], -u[1]
        for j, a in enumerate(polar):
            k = (j+1) % n
            ab = minus(polar[k], a)
            den = det(ray, ab)
            if den == 0:
                continue
            length = det(a, ab) / den
            t = det(a, ray) / den
            if length <= 0 or not 0 <= t <= 1:
                continue
            found.add(length)
            for index in ([j] if t == 0 else [k] if t == 1 else [j, k]):
                assert max((index-i) % n, (i-index) % n) <= max_arc
        assert len(found) == 1
        hits.append(found.pop())
    assert min(hits) > g
    assert any(r != 1 for r in hits)
    print(f'{n}-gon: minimum opposite radial factor {min(hits)} > {g}.')


eleven = [(10003, 2), (8413, 5406), (4154, 9096), (-1423, 9898),
          (-6549, 7557), (-9595, 2817), (-9595, -2817), (-6549, -7557),
          (-1423, -9898), (4154, -9096), (8413, -5406)]
twelve = [(10012, 19), (8660, 5000), (5000, 8660), (0, 10000),
          (-5000, 8660), (-8660, 5000), (-10000, 0), (-8660, -5000),
          (-5000, -8660), (0, -10000), (5000, -8660), (8660, -5000)]

for points, g, max_arc in [(eleven, F(191, 200), 6), (twelve, F(99, 100), 7)]:
    if max_arc == 6:
        # cos(pi/8)^8 = ((2+sqrt(2))/4)^4
        assert F(99, 70)**2 > 2
        two_start_bound = ((2+F(99, 70))/4)**4
    else:
        two_start_bound = cosine_product_bound(max_arc+2)
    assert g - (1+g)/(1+4*g) > cosine_product_bound(max_arc+1)
    assert 3*g*g*(1+4*g)/(4+g)**2 > two_start_bound
    assert cosine_product_bound(13) < F(7, 10)
    assert 18*(1-g) < 1 and 26*g > 24 and g*(1+g) > 1
    assert 25*23 / (((26+g)/g)**2+1) > F(7, 10)
    cap_test(points, g, max_arc)
