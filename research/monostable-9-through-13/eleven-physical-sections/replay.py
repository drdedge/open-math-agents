"""Check physical section exclusions for the archived eleven-source controls."""
import gzip
import json
import sys
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / 'eleven-source-witnesses'
sys.path.insert(0, str(SOURCE))
import full_sources


def samples():
    def load(name):
        return json.loads((SOURCE / name).read_text())

    trees = load('targets.json')
    specs = load('twoarc-witnesses.json')
    for name in ('all-arc-extra.json', 'collapsed-arc-extra.json',
                 'long-arc-full.json', 'template-full.json'):
        specs.update({key: record['spec'] for key, record in load(name).items()})
    # The existing replay verifies the tree and every capped source witness.
    return {key: full_sources.pts(trees[str(key)], specs[str(key)])
            for key in full_sources.check()}


def section_bounds(points, radius):
    assert len(points) == 11 and points[0] == (1, 0)
    pivot = max(range(1, 11), key=lambda i: abs(points[i][1]) / (1 + abs(points[i][0])))
    a, b = points[pivot]
    ex, ey = radius, radius * (1 + abs(a)) / abs(b)
    bounds = [[[] for _ in points] for _ in points]
    for i, j in permutations(range(11), 2):
        p, q = points[i], points[j]
        d = p[0] * q[1] - p[1] * q[0]
        delta = ex * (abs(q[1]) + abs(p[1])) + ey * (abs(q[0]) + abs(p[0])) + 2 * ex * ey
        if abs(d) <= delta:
            continue
        x, y = (q[1] - p[1]) / d, (p[0] - q[0]) / d
        dx = (2 * ey + abs(x) * delta) / (abs(d) - delta)
        dy = (2 * ex + abs(y) * delta) / (abs(d) - delta)
        slacks = []
        for hx, hy in points:
            value = 1 - hx * x - hy * y
            err = ex * abs(x) + ey * abs(y) + (abs(hx) + ex) * dx + (abs(hy) + ey) * dy
            slacks.append((value - err, value + err))
        if any(lo < 0 for h, (lo, hi) in enumerate(slacks) if h != i and points[h] != q):
            continue
        # All members of the q group bound the perturbed i line in the same
        # direction. At the tightest bound one member attains equality.
        for h, (lo, hi) in enumerate(slacks):
            if h == i or (h == j and points.count(q) == 1):
                lo = hi = F(0)
            bounds[i][h].append((max(F(0), lo), min(F(4), hi)))
    return (ex, ey), bounds


def rows(points, radius):
    errors, bounds = section_bounds(points, radius)
    inequalities = []

    def equality(row, rhs, coefficient_error=0, rhs_error=0):
        for sign in (1, -1):
            inequalities.append(({i: sign * w + coefficient_error for i, w in row.items()},
                                 sign * rhs - rhs_error))

    equality(dict.fromkeys(range(11), 1), 1)
    for axis, error in enumerate(errors):
        equality({i: p[axis] for i, p in enumerate(points)}, 0, error)
    for k in range(11):
        inequalities.append(({k: -1}, -F(1, 4)))

    for h in range(11):
        indices = {k: 11 + 10 * h + k - int(k > h) for k in range(11) if k != h}
        equality(dict.fromkeys(indices.values(), 1), 1)
        for axis, error in enumerate(errors):
            equality({variable: points[k][axis] for k, variable in indices.items()},
                     -points[h][axis] / 3, error, error / 3)
        for k, variable in indices.items():
            intervals = bounds[k][h]
            low = max((lo for lo, hi in intervals), default=0)
            high = min((hi for lo, hi in intervals), default=4)
            inequalities.extend([
                ({variable: -1}, -F(10, 27)),
                ({variable: -1, k: 4}, 0),
                ({variable: 3, k: -low}, 0),
                ({variable: -3, k: 8 + high}, 0),
            ])
    inequalities.extend([({i: 1}, 0) for i in range(121)])
    return inequalities


def verify(inequalities, proof):
    lhs = [F(0)] * 121
    rhs = F(0)
    for i, weight in proof:
        assert type(i) is int and 0 <= i < len(inequalities)
        assert type(weight) is int and weight > 0
        row, bound = inequalities[i]
        for j, c in row.items():
            lhs[j] += weight * c
        rhs += weight * bound
    assert rhs > sum(max(0, c) for c in lhs)


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    points = samples()
    with gzip.open(HERE / 'certificates.json.gz', 'rt') as stream:
        db = json.load(stream)
    assert len(points) == 104 and set(db) == set(map(str, points))
    exact_only = []
    for key in sorted(points):
        radius, proof = db[str(key)]
        radius = F(radius)
        assert radius in (0, F(1, 10000))
        verify(rows(points[key], radius), proof)
        if not radius:
            exact_only.append(key)
    assert exact_only == [1072, 1076, 1077, 1119, 1120]
    print('104 archived eleven-source configurations excluded as physical projections.')
    print('99 exclusions hold throughout two normalized Gram-row intervals of radius 1/10000.')
    print('Five exact-projection cases:', *exact_only)


if __name__ == '__main__':
    main()
