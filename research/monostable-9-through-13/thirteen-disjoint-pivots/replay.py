"""Exact exclusion for one edge contraction and one disjoint edge pivot."""
from fractions import Fraction as F
from itertools import product
import json
from math import lcm
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'thirteen-contractions'))
from exact import N, dot
from intervals import bounded, poly, rows

POLAR = [tuple(F(x, dot(n, n)) for x in n) for n in N]


def plane(point):
    denominator = lcm(*(x.denominator for x in point))
    return tuple(int(x * denominator) for x in point) + (denominator,)


def corner(t, s):
    points = list(POLAR)
    for i, j, weight in ((9, 10, t), (11, 1, s)):
        points[i] = tuple((1-weight)*x + weight*y for x, y in zip(POLAR[i], POLAR[j]))
    del points[10]
    return tuple(map(plane, points))


def centroid_box(corners, groups):
    solids = [tuple(dict.fromkeys(planes)) for planes in corners]
    assert all(bounded(solid) for solid in solids)
    extremes = [poly(solid) for solid in solids]
    intersection = tuple(dict.fromkeys(p for group in groups for p in group))
    volume, center, _, _ = poly(intersection)
    assert all(result[0] >= volume > 0 for result in extremes)
    excess = sum(result[0] - volume for result in extremes)
    weight = excess / (volume + excess)
    lo = [x + weight*(min(r[2][i] for r in extremes) - x) for i, x in enumerate(center)]
    hi = [x + weight*(max(r[3][i] for r in extremes) - x) for i, x in enumerate(center)]
    return lo, hi


def verify_leaf(t, s, radius, components):
    corners = [corner(t + d*radius, s + e*radius) for d, e in product((-1, 1), repeat=2)]
    groups = [tuple(dict.fromkeys(col)) for col in zip(*corners)]
    lo, hi = centroid_box(corners, groups)
    assert len(components) >= 2
    seen = set()
    for labels in components:
        inside = set(labels)
        assert inside and inside <= set(range(13)) and not seen & inside
        seen.update(inside)
        for i in inside:
            for j in set(range(13)) - inside:
                for a, b, c in product(groups[i], groups[i], groups[j]):
                    coeff = rows(a, b, c)
                    assert coeff[0] + sum(x*(lo[k] if x >= 0 else hi[k])
                                          for k, x in enumerate(coeff[1:])) > 0


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    data = json.loads((HERE / 'rectangles.json').read_text())
    leaves = {(F(t), F(s), F(r)): labels for t, s, r, labels in data}
    assert len(leaves) == len(data) == 10

    def descend(t, s, r):
        if (t, s, r) in leaves:
            verify_leaf(t, s, r, leaves.pop((t, s, r)))
            return
        assert r > F(1, 8)
        for d, e in product((-1, 1), repeat=2):
            descend(t + d*r/2, s + e*r/2, r/2)

    descend(F(1, 2), F(1, 2), F(1, 2))
    assert not leaves
    print('Verified 10 rectangles covering [0,1]^2. Every 13-facet member has at least two strictly stable facets.')


if __name__ == '__main__':
    main()
