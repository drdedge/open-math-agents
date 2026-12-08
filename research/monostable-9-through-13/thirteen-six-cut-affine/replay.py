"""Check the six-vertex cut's affine minimum and its perturbation radius."""
from fractions import Fraction
from itertools import combinations
import json
import lzma
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
CENSUS = HERE.parent / 'thirteen-four-vertex-cuts'
sys.path.insert(0, str(CENSUS))
from replay import base, dot
sys.path.insert(0, str(HERE.parent / 'twelve-affine'))
import certify


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    record = json.loads((CENSUS / 'six-vertex-control.json').read_text())
    normals = [n for i,n in enumerate(base.N) if i not in record['deleted']]
    offsets = [dot(n,n) for n in normals]
    normal, height = record['plane'][:3], record['plane'][3]
    original, _, _ = base.geom(normals, offsets)
    assert [i for i,v in enumerate(original) if dot(normal,v)>height] == record['removed']
    normals.append(normal)
    offsets.append(height)

    vertices, volume, moment = base.geom(normals, offsets)
    centroid = tuple(x / volume for x in moment)
    offsets = [h - dot(n,centroid) for n,h in zip(normals,offsets)]
    assert min(offsets) > 0
    adjacent = [set() for _ in normals]
    for left,right in combinations(vertices.values(),2):
        edge = left & right
        if len(edge) == 2:
            i,j = sorted(edge)
            adjacent[i].add(j)
            adjacent[j].add(i)
    data = json.loads(lzma.decompress((HERE / 'metrics.json.xz').read_bytes()))
    assert data['ids'] == list(range(13))
    assert certify.verify(data, (normals,offsets,adjacent)) == set(data['ids'])

    polars = [tuple(x/h for x in n) for n,h in zip(normals,offsets)]
    stable = []
    for i,a in enumerate(polars):
        gap = min(dot(a,a) - dot(a,b) for j,b in enumerate(polars) if j != i)
        assert gap != 0
        if gap > 0:
            stable.append(i)
    assert stable == [11,12]
    print('All 13 unique-root metric branches excluded. The Euclidean control has two stable faces.')

    radius_squared = max(dot(a,a) for a in polars)
    groups = [(11,), (9,12)]
    gap = min((dot(polars[i],polars[i]) - dot(polars[i],b))/radius_squared
              for group in groups for i in group for j,b in enumerate(polars) if j not in group)
    assert gap > Fraction(3,20)
    delta = Fraction(1,28)
    assert 4*delta + 2*delta**2 < Fraction(3,20)
    for v in vertices:
        x = tuple(t-c for t,c in zip(v,centroid))
        assert all(abs(dot(a,x)) <= 3 for a in polars)
    t = Fraction(1,560)
    shift = (3+t)/(1-t) * (((1+t)/(1-t))**3-1)
    assert shift < 1 and (t+shift)/(1-shift) < delta
    print('Distinct stable faces forced under centered Euclidean polar perturbations of radius R/28.')
    print('Raw perturbations up to 1/560 at all original vertices allow the centroid to move.')


if __name__ == '__main__':
    main()
