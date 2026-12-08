"""Verify all fourteen deletion families under arbitrary positive coordinate stretches."""
from fractions import Fraction
from functools import reduce
from math import gcd, lcm
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent.parent / "ten-affine-controls"))
from proof_core import dot, geom

def primitive(values):
    common = lcm(*(x.denominator for x in values))
    row = tuple(int(x * common) for x in values)
    divisor = reduce(gcd, row, 0)
    return tuple(x // divisor for x in row) if divisor else row

def clip(polygon, normal):
    """Clip the projective weight simplex against normal.w >= 0."""
    values = [dot(normal, p) for p in polygon]
    if min(values) >= 0:
        return polygon
    if max(values) < 0:
        return []
    result = []
    for i, (p, s) in enumerate(zip(polygon, values)):
        j = (i + 1) % len(polygon)
        q, t = polygon[j], values[j]
        if s >= 0:
            result.append(p)
        if s*t < 0:
            # The positive combination lies on the projective edge and the cut.
            z = tuple(abs(t)*a + abs(s)*b for a, b in zip(p, q))
            divisor = reduce(gcd, z)
            result.append(tuple(x // divisor for x in z))
    # Every genuine metric has all three weights strictly positive. Conversely,
    # a positive combination of the vertices has all coordinates positive if
    # no coordinate vanishes identically on this polygon (possibly a segment).
    if any(all(p[i] == 0 for p in result) for i in range(3)):
        return []
    return list(dict.fromkeys(result))

def check_deletion(A, offset, drop):
    normals, supports, adjacent = geom(range(len(A)), A, [offset]*len(A))
    polar = [tuple(Fraction(x)/h for x in n) for n,h in zip(normals,supports)]
    all_rows = [
        [primitive([x*(z-x) for x,z in zip(p,q)]) for q in polar]
        for p in polar
    ]
    choices = [
        [row[j] for j in sorted(neighbors)]
        for row,neighbors in zip(all_rows,adjacent)
    ]
    def possible(polygon, undecided):
        if not undecided:
            return True
        branches = []
        for i in sorted(undecided):
            next_polygons = []
            for row in choices[i]:
                part = clip(polygon, row)
                if part == polygon:
                    return possible(polygon, undecided-{i})
                if part:
                    next_polygons.append(part)
            if not next_polygons:
                return False
            branches.append((len(next_polygons),i,next_polygons))
        _,i,parts = min(branches, key=lambda item: item[0])
        return any(possible(part, undecided-{i}) for part in parts)

    all_faces = set(range(13))
    for root in range(13):
        assert not possible([(1,0,0),(0,1,0),(0,0,1)], all_faces-{root})

    # The inverse coordinate stretch multiplies polar normals by these factors.
    factors = (1,16,4 if drop == 5 else 8)
    weights = tuple(v*v for v in factors)
    gaps = [
        max(dot(row[j],weights) for j in all_faces-{i})
        for i,row in enumerate(all_rows)
    ]
    # Each test row was reduced by its own positive integer factor, which
    # preserves the sign of the maximum and distinguishes strict from weak feet.
    stable = [i for i,gap in enumerate(gaps) if gap < 0]
    assert all(gaps) and len(stable) == 2
    return stable, factors

def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    data = json.loads((HERE / "planes.json").read_text())
    normals = data["normals"]
    assert len(normals) == 14 and data["denominator"] > 0
    for drop in range(14):
        stable, factors = check_deletion(normals[:drop]+normals[drop+1:],
                                         data["denominator"], drop)
        print(f"Drop {drop}: minimum 2; surviving labels {stable}; polar factors {factors}.", flush=True)
    print("Verified 14 deletion families, 182 stable-label exclusions and 14 attaining metrics.")

if __name__ == "__main__":
    main()
