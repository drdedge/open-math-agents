"""Compute exact centroid and stability for paired plane-removal controls."""
from fractions import Fraction as F
from itertools import combinations

def dot(a,b):return sum(x*y for x,y in zip(a,b))

def cross(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])

def det(a,b,c):return dot(a,cross(b,c))

def verify(p):
    b=[dot(n,n) for n in p]
    def positive_dependency(ns):
        v=[(-1)**i*det(*(ns[:i]+ns[i+1:])) for i in range(4)]
        return min(v)>0 or max(v)<0
    assert any(positive_dependency(ns) for ns in combinations(p,4))
    active={}
    for ix in combinations(range(len(p)),3):
        a,c,e=[p[i] for i in ix];d=det(a,c,e)
        if not d: continue
        cof=[cross(c,e),cross(e,a),cross(a,c)]
        v=tuple(F(sum(u[k]*b[i] for u,i in zip(cof,ix)),d) for k in range(3))
        s=[h-dot(n,v) for n,h in zip(p,b)]
        if min(s)>=0:active[v]={i for i,z in enumerate(s) if z==0}
    w=0;m=[0,0,0]
    for i in range(len(p)):
        face=[v for v in active if i in active[v]]
        assert len(face)>=3
        center=tuple(sum(s)/len(face) for s in zip(*face))
        edges=[(u,v) for u,v in combinations(face,2) if len(active[u]&active[v])==2]
        assert len(edges)==len(face)
        for u,v in edges:
            z=abs(det(center,u,v));assert z>0
            w+=z
            for k in range(3):m[k]+=z*(center[k]+u[k]+v[k])
    c=[z/(4*w) for z in m]
    g=[]
    for i,(n,h) in enumerate(zip(p,b)):
        t=(h-dot(c,n))/h
        f=[x+t*y for x,y in zip(c,n)]
        assert dot(f,n)==h
        g.append(max(dot(f,v)/b[j]-1 for j,v in enumerate(p) if i!=j))
    assert 0 not in g
    return w/6,c,active,dict(faces=len(p),vertices=len(active),stable=[i for i,z in enumerate(g) if z<0],min_abs_gap=str(min(map(abs,g))))

def compare(pts,drop,parent):
    V,c,verts,full=verify(pts); retained=pts[:drop]+pts[drop+1:];W,d,without_v,without=verify(retained)
    n=pts[drop];b=dot(n,n);cap=1-V/W;height=max(dot(n,x)/b for x in without_v)-1
    roots=[i for i,p in enumerate(parent) if p is None]
    assert roots==full['stable']
    pol=[tuple(F(q,dot(n,n)-dot(n,c))for q in n) for n in pts]
    edge=[dot(pol[i],pol[j])/dot(pol[i],pol[i])-1 for i,j in enumerate(parent) if j is not None]
    assert min(edge)>0 and cap>0 and height>0
    def bin(q,p=10**8):return q.numerator*p//q.denominator
    return dict(root=roots[0],faces14=full['faces'],faces13=without['faces'],stable13=without['stable'],
                cap_fraction_bin=bin(cap),support_excess_bin=bin(height),min_margin14_bin=bin(min(edge)),bin_width='1e-8')
