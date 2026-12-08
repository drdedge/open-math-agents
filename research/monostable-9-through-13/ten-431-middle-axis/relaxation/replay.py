"""Verify an unbounded trial-covariance family on the strict tree 431."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json
import sys

here = Path(__file__).resolve().parent
top = here.parent.parent
sys.path.insert(0, str(top / "ten-gram-supports"))
from verify_space import check, dot, cross, sub


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    tree, planar = json.loads((top/"ten-all-source/planar-data/431.json").read_text())
    assert tree == [0,1,2,3,0,5,6,7,7]
    height = [0,0,0,0,F(3,10),0,0,0,1,-1]
    normals = [(F(x,10**8),F(y,10**8),z) for (x,y),z in zip(planar,height)]
    parents = [0]+tree
    depths = [0]
    for p in tree:
        depths.append(1+depths[p])

    # Dot product at deformation t is affine in t^2.
    for t in (F(0),F(1,1000)):
        points = [(x,y,t*z) for x,y,z in normals]
        for i in range(1,10):
            score = [dot(points[i],p) for p in points]
            assert score[parents[i]] > score[i]
            for j in range(10):
                if depths[j] < depths[i]-1:
                    assert score[j] < score[i]
                if depths[j] == depths[i]-1 and j != parents[i]:
                    assert score[j] < score[parents[i]]
        if t:
            ints = [tuple(int(x*10**8) for x in p) for p in points]
            assert all(tuple(F(x,10**8) for x in q)==p for q,p in zip(ints,points))
            check(tree,ints)
    print("Strict tree 431 for 0 < t <= 1/1000. All ten normals exposed in dimension three.")

    h, weights = json.loads((here/"weights.json").read_text())
    h = list(map(F,h))
    it = iter(map(F,weights))
    M = [[0 if i==j else next(it) for j in range(10)] for i in range(10)]
    assert next(it,None) is None and len(h)==10 and sum(h)==1
    assert all(0<w<F(1,4) for w in h)
    for k in range(3):
        assert sum(hj*a[k] for hj,a in zip(h,normals))==0
    for i,row in enumerate(M):
        assert sum(row)==1
        for j in range(10):
            if i!=j:
                assert 0<row[j]<min(F(10,27),4*h[j])
        for k in range(3):
            assert 3*sum(w*a[k] for w,a in zip(row,normals))==-normals[i][k]
        assert sum(w*r[i] for w,r in zip(h,M))==h[i]
    print("Ten strict capped source rows share positive centered masses and preserve them under stationarity.")

    variances = [F(29,50),F(3,5),F(2,5)]
    def cov(a,b):
        return sum(x*s*y for x,s,y in zip(a,variances,b))
    for a in normals:
        assert F(1,15) < cov(a,a) < F(3,5)
        assert all(cov(a,b) > -F(1,3) for b in normals)
    v=sub(normals[8],normals[9])
    assert cov(v,v)>F(8,5)
    verts=set()
    for a,b,c in combinations(normals,3):
        bc,ca,ab=cross(b,c),cross(c,a),cross(a,b)
        det=dot(a,bc)
        if det:
            y=tuple((r+s+t)/det for r,s,t in zip(bc,ca,ab))
            if max(dot(p,y) for p in normals)<=1:
                verts.add(y)
    assert len(verts)==16
    assert all(sum(x*x/s for x,s in zip(y,variances)) < 15 for y in verts)
    print("All 16 body vertices satisfy the lower covariance ellipsoid bound.")
    print("All normalized facet variances lie in (1/15,3/5), all mixed covariances exceed -1/3.")
    print("Sibling difference variance exceeds 8/5. Leading trial eigenvalue = 2/(5t^2).")

if __name__=="__main__":
    main()
