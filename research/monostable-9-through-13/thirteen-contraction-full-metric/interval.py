"""Rational bounding boxes for centered polar points along a contraction."""
import sys
from itertools import combinations, product
from fractions import Fraction as F
from pathlib import Path
D=Path(__file__).resolve().parent.parent
sys.path[:0]=[str(D/'thirteen-contractions'),str(D/'monostable-affine')]
from intervals import P, merge, poly, centralbox, det, original_edges
from affine import bil
def plus(a,b):return (a[0]+b[0],a[1]+b[1])
def minus(a,b):return (a[0]-b[1],a[1]-b[0])
def times(a,b):
    r=[x*y for x in a for y in b]
    return(min(r),max(r))
def irow(a,b):
    pairs=[(0,0),(1,1),(2,2),(1,2),(0,2),(0,1)]
    return [times(a[i],b[j]) if i==j else plus(times(a[i],b[j]),times(a[j],b[i])) for i,j in pairs]
def adjacency(points,other):
    # Each difference has a positive denominator. Its numerator suffices
    # for the sign of the tetrahedron determinant.
    adj=[set() for p in points]
    def differences(verts):
        return [[tuple(a[k]*b[3]-b[k]*a[3] for k in range(3))
                 for b in verts] for a in verts]
    endpoints=[differences(v) for v in (points,other)]
    for ids in combinations(range(len(points)),3):
        i,j,k=ids
        signs=[det(ds[i][l],ds[j][l],ds[k][l]) for ds in endpoints
               for l in range(len(points)) if l not in ids]
        if min(signs)>0 or max(signs)<0:
            for i,j in combinations(ids,2):adj[i].add(j);adj[j].add(i)
    return adj if sum(map(len,adj))==66 else [set(range(13))-{i} for i in range(13)]
def boxes(edge,s,t,scales=(2000,200,200)):
    assert edge in original_edges()
    fixed=tuple(p for i,p in enumerate(P) if i not in edge)
    A,B=merge(edge,s),merge(edge,t)
    a,b=(*fixed,A),(*fixed,B)
    assert all(p[3]>0 for p in a+b)
    coord=lambda p:tuple(F(x,p[3]) for x in p[:3])
    ps,qs=[list(map(coord,planes)) for planes in (a,b)]
    adj=adjacency(a,b)
    low,high,S=centralbox(poly(a),poly(b),poly((*fixed,A,B)))
    cs=list(zip([F(z,S) for z in low],[F(z,S) for z in high]))
    points=[]
    for p,q in zip(ps,qs):
        v=[(min(x,y),max(x,y)) for x,y in zip(p,q)]
        h=(F(1),F(1))
        for x,y in zip(v,cs):h=minus(h,times(x,y))
        assert h[0]>0
        points.append([times(times(x,(1/h[1],1/h[0])),(z,z)) for x,z in zip(v,scales)])
    return points,adj
