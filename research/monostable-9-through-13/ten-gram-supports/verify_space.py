import json
from pathlib import Path
from itertools import combinations
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def cross(u,v):return (u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0])
def dot(u,v):return sum(x*y for x,y in zip(u,v))
def check(p,A):
    assert len(p)==9 and len(A)==10 and all(len(x)==3 and all(type(v)is int for v in x)for x in A)
    assert all(type(parent)is int and 0<=parent<i for i,parent in enumerate(p,1))
    d=[0]
    for parent in p:d.append(d[parent]+1)
    for i,par in enumerate(p,1):
        assert dot(A[i],A[par])>dot(A[i],A[i])
        for k,dep in enumerate(d):
            if dep<d[i]-1:assert dot(A[i],A[k])<dot(A[i],A[i])
            if dep==d[i]-1 and k!=par:assert dot(A[i],A[k])<dot(A[i],A[par])
    pairs=[sub(a,b)for a,b in combinations(A,2)]
    assert any(dot(cross(a,b),c) for a,b,c in combinations(pairs,3))
    # Ordering cones on the 2-sphere meet at intersections of pairs of ordering walls.
    for a,b in combinations(pairs,2):
        u=cross(a,b)
        if not any(u):continue
        for sign in (-1,1):
            f=[sign*dot(u,v) for v in A]
            for h in range(10):
                g=sorted(f[:h]+f[h+1:]);assert 10*g[0]+10*g[1]+7*g[2]<-9*f[h]
    # The supporting facets through each i have no common vertex other than i.
    shared=[set(range(10))for _ in A]
    for a,b,c in combinations(A,3):
        u=cross(sub(b,a),sub(c,a))
        if not any(u):continue
        scores=[dot(u,sub(v,a)) for v in A]
        if min(scores)<0<max(scores):continue
        face={i for i,q in enumerate(scores)if q==0}
        for i in face: shared[i]&=face
    assert all(q=={i} for i,q in enumerate(shared))
if __name__=='__main__':
    root=Path(__file__).parent;db=json.loads((root/'targets.json').read_bytes())
    for f in sorted((root/'space-data').glob('*.json')):
        p,A=json.loads(f.read_bytes());assert p==db[f.stem];check(p,A);print(f.stem,'rank three, all exposed, capped sources verified')
