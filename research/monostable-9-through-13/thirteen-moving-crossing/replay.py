"""Replay a rational moving-plane path through a single facet disappearance."""
from fractions import Fraction as F
from itertools import combinations
from math import lcm
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'ten-affine-controls'))
from proof_core import det, dot, geom

DROP = 4
KEEP = [i for i in range(14) if i != DROP]
TRIANGLE = (6, 2, 12)
LOW, HIGH = F(21, 512), F(169, 4096)
DATA = json.loads((HERE / 'path.json').read_text())


def unpack(rows):
    assert len(rows) == 14 and all(len(p) == 4 and p[3] > 0 for p in rows)
    return [tuple(F(z, p[3]) for z in p[:3]) for p in rows]


START, END = map(unpack, (DATA['start'], DATA['end']))


def points(t):
    return [tuple(x + t*(y-x) for x, y in zip(a, b)) for a, b in zip(START, END)]


def difference(p, q):
    return tuple(x-y for x, y in zip(p, q))


def side(t, i):
    pts = points(t)
    p, q, r = (pts[j] for j in TRIANGLE)
    return det(difference(q, p), difference(r, p), difference(pts[i], p))


def bernstein(function):
    # Every determinant in use has degree at most three.
    a, b, c, d = [function(LOW + (HIGH-LOW)*j/3) for j in range(4)]
    return [a, (18*b-9*c-5*a+2*d)/6, (18*c-9*b-5*d+2*a)/6, d]


def bounded_throughout():
    # A tetrahedron of retained normals containing the origin strictly proves boundedness.
    for ids in combinations(KEEP, 4):
        def cofactor(t, j):
            a = points(t)
            return (-1)**j * det(*(a[i] for h, i in enumerate(ids) if h != j))
        vals = [cofactor(LOW, j) for j in range(4)]
        sign = 1 if min(vals) > 0 else -1
        if min(sign*x for x in vals) <= 0:
            continue
        if all(min(bernstein(lambda t: sign*cofactor(t, j))) > 0 for j in range(4)):
            return
    raise AssertionError('No spanning positive dependence throughout the bracket.')


def radial_determinant(t, j, triangle=TRIANGLE):
    a = points(t)
    cols = [a[i] for i in triangle]
    if j < 3:
        cols[j] = a[DROP]
    return det(*cols)


def inside_at(t, triangle):
    denominator = radial_determinant(t, 3, triangle)
    if not denominator:
        return False
    weights = [radial_determinant(t, j, triangle)/denominator for j in range(3)]
    return min(weights) > 0 and sum(weights) < 1


def crossing():
    bounded_throughout()
    directions = DATA['exposing_directions']
    assert len(directions) == len(KEEP)
    for i, direction in zip(KEEP, directions):
        for t in (LOW, HIGH):
            a = points(t)
            assert all(dot(a[i], direction) > dot(a[j], direction) for j in range(14) if j != i)
    sign = 1 if side(HIGH, DROP) > 0 else -1
    for i in set(KEEP) - set(TRIANGLE):
        assert min(bernstein(lambda t: sign*side(t, i))) > 0
    cubic = bernstein(lambda t: sign*side(t, DROP))
    assert cubic[0] < 0 < cubic[-1] and all(x < y for x, y in zip(cubic, cubic[1:]))
    radial_sign = 1 if radial_determinant(HIGH, 3) > 0 else -1
    for j in range(4):
        assert min(bernstein(lambda t: radial_sign*radial_determinant(t, j))) > 0
    assert inside_at(HIGH, TRIANGLE)
    assert any(inside_at(F(1), triple) for triple in combinations(KEEP, 3))
    print('Original face 4 disappears once in the bracket (21/512, 169/4096).')


def classify(t, ids, faces, vertices, stable):
    a = points(t)
    ns, bs = [], []
    for i in ids:
        den = lcm(*(x.denominator for x in a[i]))
        ns.append(tuple(int(x*den) for x in a[i]))
        bs.append(den)
    normals, h, adjacency = geom(range(len(ids)), ns, bs)
    assert len(normals) == faces and 2 + sum(map(len, adjacency))//2 - faces == vertices
    accepted = []
    for i, n in enumerate(normals):
        slack = min(dot(n, n)*h[j] - dot(n, other)*h[i]
                    for j, other in enumerate(normals) if i != j)
        assert slack != 0
        if slack > 0:
            accepted.append(ids[i])
    assert accepted == stable
    print(f't={t}: {faces} facets, {vertices} vertices, strictly stable original labels {accepted}.')


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions for replay.')
    # The start is a uniform rescaling of the independently archived fourteen-face control.
    feet = json.loads((HERE.parent/'thirteen-facet-collapse/paired_control.json').read_text())['feet']
    polar = [tuple(F(x, dot(n, n)) for x in n) for n in feet]
    scale = START[0][1]/polar[0][1]
    assert scale > 0 and all(tuple(x*scale for x in p) == q for p, q in zip(polar, START))
    crossing()
    classify(F(0), list(range(14)), 14, 24, [10])
    classify(LOW, list(range(14)), 14, 24, [0, 2, 6, 10, 12])
    classify(HIGH, KEEP, 13, 22, [0, 2, 6, 10, 12])
    classify(F(1), KEEP, 13, 22, [6, 10])


if __name__ == '__main__':
    main()
