"""Certify robust signed maximal minors for the deletion-1 branch tree."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from interval import *
from functools import cache
import json,lzma
from importlib.util import spec_from_file_location,module_from_spec
from affine import geom
spec=spec_from_file_location('tenproof',D/'ten-affine-neighborhoods/replay.py')
proof=module_from_spec(spec)
spec.loader.exec_module(proof)
dr=1
edge=(1,3)
ids=[i for i in range(14) if i!=dr]
def prepare():
    data=json.loads(lzma.decompress((D/'monostable-affine/single-deletions.json.xz').read_bytes()))[dr]
    adj=geom(ids)[2]
    patch=json.loads(lzma.decompress((D/f'thirteen-affine-neighborhoods/patch-{dr}.xz').read_bytes()))
    def amend(node,path):
        if path in patch:return patch[path]
        if isinstance(node,dict) and 'children' in node:
            i=node['face']
            return dict(face=i,children=[amend(c,path+'/'+str(j)) for j,c in zip(sorted(adj[i]),node['children'])])
        return node
    roots={k:amend(v,k) for k,v in data['roots'].items()}
    return proof.branch_circuits(dict(roots=roots,ids=list(range(13))),adj),adj
def check(width,leaves,adj):
    points,actual=boxes(edge,1-width,F(1),scales=(200,200,200))
    labels=[i for i in ids if i!=3]+[3]
    perm=[labels.index(i) for i in ids]
    assert [{labels[j] for j in actual[k]} for k in perm]==[{ids[j] for j in nb} for nb in adj]
    points=[points[k] for k in perm]
    I=1<<48
    @cache
    def row(k):
        if k[0]=='d':
            vec=list(map(int,k[1:].split(',')))
            r=[(F(x),F(x)) for x in bil(vec,vec)]
        else:
            i,j=map(int,k[1:].split('-'))
            a,b=points[i],points[j]
            r=irow(a,[minus(y,x) for x,y in zip(a,b)]) if k[0]=='b' else [minus(y,x) for x,y in zip(irow(a,a),irow(b,b))]
        scale=max(abs(z) for pair in r for z in pair)
        m=[int(I*(u+v)/(2*scale)) for u,v in r]
        e=[max(abs(I*u/scale-z),abs(I*v/scale-z)).__ceil__() for (u,v),z in zip(r,m)]
        return m,e
    @cache
    def minor(keys):
        boxes=[row(k) for k in keys]
        A=[m for m,e in boxes]
        E=[e for m,e in boxes]
        # Floating-point Gaussian elimination only proposes an inverse.
        aug=[[x/I for x in r]+[float(i==j) for j in range(6)] for i,r in enumerate(A)]
        for j in range(6):
            pivot=max(range(j,6),key=lambda i:abs(aug[i][j]))
            aug[j],aug[pivot]=aug[pivot],aug[j]
            aug[j]=[x/aug[j][j] for x in aug[j]]
            for i in range(6):
                if i!=j:
                    coef=aug[i][j]
                    aug[i]=[x-coef*y for x,y in zip(aug[i],aug[j])]
        B=[[int(x*I) for x in row[6:]] for row in aug]
        delta=[]
        for i in range(6):
            line=[]
            for j,col in enumerate(zip(*B)):
                residual=sum(x*y for x,y in zip(A[i],col))-I**2*int(i==j)
                line.append(abs(residual)+sum(x*abs(y) for x,y in zip(E[i],col)))
            delta.append(line)
        # A positive v with delta v < I^2 v bounds the weighted infinity
        # norm of Id - (A+error)B/I^2 below one for every interval matrix.
        v=[1]*6
        for _ in range(8):
            w=[sum(x*y for x,y in zip(row,v)) for row in delta]
            if all(wi<I**2*vi for wi,vi in zip(w,v)):break
            v=[z*I//max(w)+1 for z in w]
        else:raise AssertionError(keys)
        return proof.det_int(A)>0
    for leaf in sorted(leaves):
        signs=[minor(leaf[:i]+leaf[i+1:])^(i%2==1) for i in range(7)]
        assert len(set(signs))==1
    print(f'Edge {edge}, parameter [{1-width},1], checked {len(leaves)} circuits and {minor.cache_info().misses} distinct minors.',flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    leaves,adj=prepare()
    for q in map(int,sys.argv[1:] or ['15']):check(F(1,2**q),leaves,adj)
