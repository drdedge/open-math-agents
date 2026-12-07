"""Enumerate bounded subfamilies of Reshetov's planes by exact homogeneous arithmetic."""
from itertools import combinations
from math import gcd,lcm
from collections import Counter
from exact import N,dot,cross,det
import json
B=[dot(n,n) for n in N]
def bit(i):return 1<<i
def masks(ids):return sum(bit(i) for i in ids)
def prep():
    vertices={}
    for ids in combinations(range(14),3):
        a,b,c=(N[i] for i in ids);d=det(a,b,c)
        if not d:continue
        cof=[cross(b,c),cross(c,a),cross(a,b)]
        h=[sum(B[i]*v[k] for i,v in zip(ids,cof)) for k in range(3)]+[d]
        z=gcd(*h)*(1 if d>0 else -1)
        p=tuple(t//z for t in h)
        if p not in vertices:
            s=[k*p[3]-dot(n,p[:3]) for n,k in zip(N,B)]
            vertices[p]=[masks(i for i,t in enumerate(s) if t<0),masks(i for i,t in enumerate(s) if t==0),[]]
        vertices[p][2].append(masks(ids))
    recession=set()
    for a,b in combinations(N,2):
        q=cross(a,b)
        if any(q):
            for sign in (1,-1):recession.add(masks(i for i,v in enumerate(N) if sign*dot(q,v)>0))
    bounded_witnesses=[]
    for ids in combinations(range(14),4):
        p=[N[i] for i in ids]
        cof=[(-1)**i*det(*(p[:i]+p[i+1:])) for i in range(4)]
        if min(cof)>0 or max(cof)<0:bounded_witnesses.append(masks(ids))
    return list(vertices.items()),recession,bounded_witnesses
def evaluate(ids,verts,rays,bounded_witnesses):
    mask=masks(ids)
    if any(not mask&r for r in rays):return
    assert any(mask&t==t for t in bounded_witnesses)
    active=[(p,m&mask) for p,(bad,m,ts) in verts if not bad&mask and any(t&mask==t for t in ts)]
    # Full dimensionality follows from positive offsets. A finite polytope has vertices.
    assert active
    D=lcm(*(p[3] for p,m in active))
    V=[tuple(q*(D//p[3]) for q in p[:3]) for p,m in active]
    W=0;M=[0,0,0]
    for i in ids:
        face=[j for j,(p,m) in enumerate(active) if m&bit(i)]
        assert len(face)>=3
        anchor=V[face[0]]
        edges=0
        for j,k in combinations(face,2):
            if (active[j][1]&active[k][1]).bit_count()!=2:continue
            edges+=1
            w=abs(det(anchor,V[j],V[k]));W+=w
            for t in range(3):M[t]+=w*(anchor[t]+V[j][t]+V[k][t])
        assert edges==len(face)
    assert W>0
    C=4*W*D;stable=ties=0
    for i in ids:
        n=N[i];h=B[i];d=h*C-dot(n,M)
        foot=tuple(h*M[t]+d*n[t] for t in range(3))
        v=max(dot(N[j],foot)-B[j]*h*C for j in ids if j!=i)
        stable+=v<0;ties+=v==0
    return stable,ties
def main():
    verts,rays,bounded_witnesses=prep();logs={}
    for n in range(9,14):
        dist=Counter();ties=0
        for ids in combinations(range(14),n):
            r=evaluate(ids,verts,rays,bounded_witnesses)
            if r is not None:dist[r[0]]+=1;ties+=bool(r[1])
        assert min(dist)>=2
        logs[n]=dict(bounded=sum(dist.values()),stable_counts=dict(sorted(dist.items())),boundary_cases=ties)
    print(json.dumps(logs,indent=2))
if __name__=='__main__':main()
