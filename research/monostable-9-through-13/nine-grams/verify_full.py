"""Check exact physical polar realizations and their uniform-volume centroids."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from collections import Counter
import json,gzip
from verify import canonical_shape,shapes
def diff(a,b):return tuple(x-y for x,y in zip(a,b))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return tuple(a[(i+1)%3]*b[(i+2)%3]-a[(i+2)%3]*b[(i+1)%3]for i in range(3))
def det(a,b,c):return dot(cross(a,b),c)
def verify(data):
    A=data['points'];tree=data['parents']
    assert len(A)==9 and all(len(a)==3 and all(type(x)is int for x in a)for a in A)
    assert len(tree)==8 and all(type(p)is int and 0<=p<i for i,p in enumerate(tree,1))
    depth=[0]
    for p in tree:depth.append(depth[p]+1)
    for i,p in enumerate(tree,1):
        assert dot(A[i],diff(A[p],A[i]))>0
        for k,d in enumerate(depth):
            if d<depth[i]-1:assert dot(A[i],diff(A[i],A[k]))>0
            if d==depth[i]-1 and k!=p:assert dot(A[i],diff(A[p],A[k]))>0
    # Oriented supporting triples of polar points give all primal vertices and active sets.
    verts={}
    for i,j,k in combinations(range(9),3):
        g=cross(diff(A[j],A[i]),diff(A[k],A[i]))
        b=dot(g,A[i]);h=[dot(g,v)-b for v in A]
        if not any(h) or min(h)<0<max(h):continue
        if max(h)>0:g=tuple(-e for e in g);b=-b
        assert b>0 and min(3*b+dot(g,v)for v in A)>0
        active=tuple(t for t,v in enumerate(h)if v==0)
        verts[active]=tuple(Fraction(v,b)for v in g)
    assert any(det(a,b,c)for a,b,c in combinations(verts.values(),3))
    vol=0;mom=[0,0,0]
    for i in range(9):
        active=[t for t in verts if i in t]
        assert len(active)>=3
        center=tuple(sum(verts[t][r] for t in active)/len(active) for r in range(3))
        edges=0
        for t,u in combinations(active,2):
            if len(set(t)&set(u))<2:continue
            x,y=verts[t],verts[u]
            wt=abs(det(center,x,y));assert wt>0
            edges+=1;vol+=wt
            for r in range(3):mom[r]+=wt*(center[r]+x[r]+y[r])
        assert edges==len(active)
    g=[v/(4*vol) for v in mom]
    B=[]
    for v in A:
        h=1-dot(g,v);assert h>0
        B.append(tuple(x/h for x in v))
    stable=[]
    for i,v in enumerate(B):
        m=max(dot(v,diff(w,v))for k,w in enumerate(B)if k!=i)
        assert m!=0
        if m<0:stable.append(i)
    assert len(stable)>=2
    return stable
if __name__=='__main__':
    here=Path(__file__).parent
    data=json.loads((here/'full_dimensional.json').read_text())+[json.loads((here/'three_dimensional.json').read_text())]
    ct=Counter();admitted=set()
    for r in data:
        ct[len(verify(r))]+=1
        s=canonical_shape(r['parents']);assert s not in admitted;admitted.add(s)
    excluded={canonical_shape(r['parents'])for r in json.loads(gzip.decompress((here/'nine.json.gz').read_bytes()))}
    print('Certified',len(admitted),'full-dimensional strict models. Stable faces at volume centroids:',sorted(ct.items()))
    print('Unclassified',len(shapes(9)-excluded-admitted))
    assert not excluded&admitted and admitted|excluded==shapes(9)
    assert len(admitted)==24 and len(excluded)==262
