"""Reconstruct a uniform fifteen-facet example with a half-turn of symmetry."""
from fractions import Fraction as F
import json
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent.parent/'ten-affine-controls'))
from proof_core import geom, dot

def main():
    if not __debug__:
        raise RuntimeError('Enable assertions for replay.')
    data=json.loads((HERE/'planes.json').read_text())
    S=data['scale']; E=data['transverse_divisor']; cap=F(data['cap_height'])
    assert type(S) is int and type(E) is int and min(S,E,cap)>0
    rings=data['ring_rows']
    assert len(rings)==7 and all(len(v)==3 and all(type(x) is int for x in v) for v in rings)
    side=[(u*E,w,b*E) for u,w,b in rings]
    normals=[(0,0,cap.denominator)]+side+[(-u,-w,b) for u,w,b in side]
    offsets=[cap.numerator]+[S*E]*14
    ns,hs,adj=geom(range(15),normals,offsets)
    assert all(len(neighbors)>=3 for neighbors in adj)
    centroid_z=F(offsets[0]-hs[0],normals[0][2])
    assert all(h==t-c*centroid_z for (a,b,c),h,t in zip(ns,hs,offsets))
    p=[tuple(F(x,h) for x in a) for a,h in zip(ns,hs)]
    gaps=[max(dot(a,b)/dot(a,a)-1 for j,b in enumerate(p) if j!=i) for i,a in enumerate(p)]
    assert all(gaps) and [i for i,g in enumerate(gaps) if g<0]==[0]
    undirected_edges=sum(map(len,adj))//2
    vertices=undirected_edges-15+2
    print(f'15 genuine facets, {vertices} vertices, half-turn symmetry, stable facet 0.')
    print('Minimum absolute normalized blocker gap exceeds',F(int(min(map(abs,gaps))*10**9),10**9))
    print('Axial volume centroid lies between',F((centroid_z*10**9).__floor__(),10**9),'and',F((centroid_z*10**9).__ceil__(),10**9))
if __name__=='__main__':main()
