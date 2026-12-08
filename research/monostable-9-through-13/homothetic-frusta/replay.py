"""Replay the frustum bounds and a rational oblique decagonal frustum."""
from fractions import Fraction as F
from pathlib import Path
import runpy
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT / 'ten-affine-controls'))
from proof_core import dot, geom


def example(bottom, check_planar_feet=False):
    shear = (32,7)
    height, scale = 3, F(1,2)
    g = (1+2*scale+3*scale**2)/(4*(1+scale+scale**2))
    sides = list(zip(bottom,bottom[1:]+bottom[:1]))
    signed_areas = [x*v-u*y for (x,y),(u,v) in sides]
    signed_total = sum(signed_areas)
    assert signed_total>0
    barycenter = [F(sum((a[j]+b[j])*w for (a,b),w in zip(sides,signed_areas)),3*signed_total)
                  for j in range(2)]
    center = [g*x+(1-(1-scale)*g)*q for x,q in zip(shear,barycenter)] + [height*g]
    if check_planar_feet:
        for a,b in sides:
            edge = tuple(y-x for x,y in zip(a,b))
            along = dot(edge, [x-y for x,y in zip(barycenter,a)])
            assert 0 < along < dot(edge,edge)

    normals, offsets = [(0,0,-1),(0,0,1)], [0,height]
    for i,left in enumerate(bottom):
        right = bottom[(i+1)%len(bottom)]
        n = (right[1]-left[1],left[0]-right[0])
        h = dot(n,left)
        assert h>0 and all(dot(n,p)<=h for p in bottom)
        normals.append((n[0],n[1],((1-scale)*h-dot(n,shear))/height))
        offsets.append(h)
    hs = [h-dot(a,center) for h,a in zip(offsets,normals)]
    # Integral halfspaces about the predicted centroid allow an independent
    # polyhedral volume integration to verify that all three first moments vanish.
    from math import lcm
    unscaled = [lcm(*[F(x).denominator for x in (*a,h)]) for a,h in zip(normals,hs)]
    ns = [tuple(int(z*x) for x in a) for z,a in zip(unscaled,normals)]
    offsets = [int(z*h) for z,h in zip(unscaled,hs)]
    _, actual, _ = geom(range(len(ns)),ns,offsets)
    assert list(actual) == offsets and min(offsets)>0
    polars = [tuple(F(x,h) for x in n) for n,h in zip(ns,offsets)]
    gaps = [min(dot(a,a)-dot(a,b) for j,b in enumerate(polars) if j!=i)
            for i,a in enumerate(polars)]
    assert all(gaps) and max(gaps[:2])<0
    stable = [i for i,g in enumerate(gaps) if g>0]
    assert len(stable)>=2
    print(len(polars),'facets, both caps unstable, strictly stable lateral labels',stable)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    runpy.run_path(str(ROOT/'pyramidal/central_nine.py'),run_name='__main__')
    helper = runpy.run_path(str(ROOT/'antipodal-paths/replay.py'))
    _, upper = helper['cosine_product'](11)
    # b=3+12k³/((1-k)(1+2k+3k²)); the fraction increases with k:
    # its reciprocal apart from constants is k^-3+k^-2+k^-1-3.
    k = F(2,5)
    b = 4*(1+k+k*k)/((1-k)*(1+2*k+3*k*k))-1
    assert b/(b+2)>upper
    print('Twenty-sided caps with scale ratio at least 2/5 satisfy the cosine obstruction.')
    example([(5,0),(4,3),(2,5),(-1,6),(-4,4),(-5,0),(-4,-3),(-2,-5),(1,-6),(4,-4)])
    example([(10,0),(8,5),(4,9),(-1,10),(-7,8),(-10,3),(-10,-3),
             (-7,-8),(-1,-10),(4,-9),(8,-5)], check_planar_feet=True)
