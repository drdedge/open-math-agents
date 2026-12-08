"""Replay strict conditioned Gram-block primals and three lower-cap spatial controls."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
import gzip
import json
import sys

HERE = Path(__file__).resolve().parent
GRAM = HERE.parent / "ten-gram-supports"
ALL_SOURCE = HERE.parent / "ten-all-source"
sys.path[:0] = [str(ALL_SOURCE), str(GRAM)]

from box_lift import intervals
from optimized import tighten
from primal_all import valid
from rules import shape_rows
from verify_cap import forms, pairs
from verify_space import check as check_spatial
from verify_space import cross, dot, sub

BRANCHES = {545: 7, 546: 7, 547: 7, 575: 7, 651: 6, 690: 6, 714: 5}
CONTROL_CAPS = {
    545: Fraction(37, 100),
    546: Fraction(319, 1000),
    547: Fraction(306, 1000),
}


def read_gzip(path):
    return json.loads(gzip.decompress(path.read_bytes()))


def blocks(common, sources):
    yield common
    for source in sources:
        for block in source:
            yield block
            yield [10*x - 27*b for x, b in zip(common, block)]


def verify_branch(label, root_minimizer, parents):
    name = f"{label}-{root_minimizer}.gz"
    common, sources = read_gzip(HERE / "primals" / name)
    valid(common, sources, parents)
    shape = shape_rows(parents, root_minimizer)
    all_rows = dict.fromkeys(tuple(row) for row in [*forms(parents, root_minimizer), *shape])
    rows = [[v * (1 + (a != b)) for v, (a,b) in zip(row,pairs)]
            for row in all_rows]
    bounds = tighten(parents, root_minimizer, intervals(parents, root_minimizer),
                     read_gzip(HERE / "ranges" / name))
    margin = Fraction(2)
    for block in blocks(common, sources):
        assert all(sum(x*v for x,v in zip(block,row)) > 0 for row in rows)
        assert block[0] > 0
        for t, pair in enumerate(pairs[1:], 1):
            lower, upper = bounds[pair]
            value = Fraction(block[t], block[0])
            margin = min(margin, value - lower, upper - value)
    assert margin > 0
    print(f"{label}-{root_minimizer} verified 181 strict blocks, {len(shape)} branch shape rows, "
          f"minimum normalized interval slack {float(margin):.9g}")


def critical_cap(points, strict_cap):
    lower = Fraction(1, 9)
    walls = [sub(a,b) for a,b in combinations(points,2)]
    for a,b in combinations(walls,2):
        ray = cross(a,b)
        if not any(ray):
            continue
        for sign in (-1, 1):
            scores = [sign*dot(ray,point) for point in points]
            for h, value in enumerate(scores):
                g = sorted(scores[:h] + scores[h+1:])
                slots = 1 // strict_cap
                minimum = strict_cap*sum(g[:slots]) + (1-slots*strict_cap)*g[slots]
                assert value + 3*minimum < 0
                for m in range(8, 0, -1):
                    numerator = value + 3*g[m]
                    denominator = 3*(m*g[m] - sum(g[:m]))
                    if m*numerator > denominator:
                        continue
                    if numerator*lower.denominator > denominator*lower.numerator:
                        lower = Fraction(numerator, denominator)
                    break
                else:
                    raise AssertionError("unrestricted simplex fails")
    assert lower < strict_cap
    return lower


def main():
    targets = json.loads((ALL_SOURCE / "targets.json").read_bytes())
    for label, j in BRANCHES.items():
        verify_branch(label, j, tuple(targets[str(label)]))
    for label, strict_cap in CONTROL_CAPS.items():
        parents, points = json.loads((HERE / "controls" / f"{label}.json").read_bytes())
        assert parents == targets[str(label)]
        check_spatial(parents, points)
        threshold = critical_cap(points, strict_cap)
        print(f"{label} verified three-dimensional exposed control, "
              f"strict cap {strict_cap}, exact threshold {threshold}")


if __name__ == "__main__":
    main()
