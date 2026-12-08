"""Certify normal-coordinate boxes at bistable Reshetov deletion solids."""
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations
import sys,lzma,json
HERE=Path(__file__).resolve().parent
D=HERE.parent
sys.path[:0]=[str(D/'ten-affine-neighborhoods'),str(D/'monostable-affine')]
from importlib.util import spec_from_file_location, module_from_spec
spec=spec_from_file_location("ten_neighborhood_replay",D/"ten-affine-neighborhoods"/"replay.py")
proof=module_from_spec(spec)
spec.loader.exec_module(proof)
from proof_core import dot,det
branch_circuits=proof.branch_circuits
circuit_margin=proof.circuit_margin
outer_radius=proof.outer_radius
difference=proof.difference
blockers=proof.blockers
GRID=proof.GRID
from affine import geom

def certify(dr,data):
    ids=data['ids'];assert ids==[i for i in range(14) if i!=dr]
    ns,hs,adj=geom(ids)
    points=[tuple(F(x,h)for x in n)for n,h in zip(ns,hs)]
    scale=max(abs(x)for p in points for x in p)
    points=[tuple(x/scale for x in p)for p in points]
    patch=json.loads(lzma.decompress((HERE/f'patch-{dr}.xz').read_bytes()));used=set()
    def amend(node,path):
        if path in patch:
            assert isinstance(node,list);used.add(path);return patch[path]
        if isinstance(node,dict) and 'children' in node:
            i=node['face'];assert len(node['children'])==len(adj[i])
            return dict(face=i,children=[amend(c,path+'/'+str(j))for c,j in zip(node['children'],sorted(adj[i]))])
        return node
    roots={k:amend(v,k) for k,v in data['roots'].items()};assert used==set(patch)
    leaves=branch_circuits({'roots':roots,'ids':list(range(13))},adj)
    margin,row_scale=circuit_margin(points,leaves);assert margin>F(7000,GRID)
    facets=[];det_margin=None
    for i,j,k in combinations(range(13),3):
        a,b,c=[points[t]for t in (i,j,k)]
        ds=[det(difference(a,p),difference(b,p),difference(c,p))for t,p in enumerate(points)if t not in (i,j,k)]
        if min(ds)<0<max(ds):continue
        assert all(ds) and (min(ds)>0 or max(ds)<0)
        facets.append((i,j,k));v=min(map(abs,ds));det_margin=v if det_margin is None else min(v,det_margin)
    assert len(facets)==22 and set().union(*map(set,facets))==set(range(13))
    edges={frozenset(e)for f in facets for e in combinations(f,2)}
    assert len(edges)==33 and edges=={frozenset([i,j])for i,nb in enumerate(adj)for j in nb}
    g=[1,1,1,0,0,0]
    gaps=[max(dot(g,blockers(points,i,j))for j in range(13)if j!=i)for i in range(13)]
    stable=[ids[i]for i,z in enumerate(gaps)if z<0];assert all(gaps) and len(stable)==2
    centered=F(1,2)
    while True:
        e=8*centered+4*centered**2;eta=F(1,GRID)+e/row_scale
        if eta<=F(1,10) and 7000*eta<margin and 336*centered<det_margin and 3*e<min(map(abs,gaps)):break
        centered/=2
    R=outer_radius(points);raw=centered
    while True:
        if raw*R<1:
            s=1/(1-raw*R);t=1/(1+raw*R)
            shift=(1+raw)*s*R*((s/t)**3-1)
            if shift<1 and (raw+shift)/(1-shift)<=centered:break
        raw/=2
    print(f'Deletion {dr}: {len(leaves)} strict seven-circuits, {len(used)} revised leaves, {len(facets)} supporting triangles; centered {centered}, raw {raw}, Euclidean stable original labels {stable}',flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    data=json.loads(lzma.decompress((D/'monostable-affine/single-deletions.json.xz').read_bytes()))
    for dr in map(int,sys.argv[1:] or ['1','9','10']):certify(dr,data[dr])
