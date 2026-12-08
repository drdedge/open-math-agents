"""Exact integration, facet geometry and affine-metric certificate arithmetic."""
import itertools,math
from fractions import Fraction as F
from functools import reduce

def dot(x,y): return sum(a*b for a,b in zip(x,y))

def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])

def det(a,b,c): return dot(a,cross(b,c))

def geom(ids, normals, offsets):
    ns = [normals[i] for i in ids]
    bs = [dot(n,n) for n in ns] if offsets is None else [offsets[i] for i in ids]
    # An unbounded full-dimensional intersection has an extreme recession ray
    # crossing two independent input planes (the normals span 3-space here).
    assert any(det(*t) for t in itertools.combinations(ns,3))
    for n,m in itertools.combinations(ns,2):
        d=cross(n,m)
        if any(d):
            signs=[dot(k,d) for k in ns]
            if min(signs)>=0 or max(signs)<=0: return None
    verts={}
    for i,j,k in itertools.combinations(range(len(ns)),3):
        a,b,c=ns[i],ns[j],ns[k]
        den=det(a,b,c)
        if den==0: continue
        num=tuple(sum(h*t for h,t in zip((bs[i],bs[j],bs[k]),col)) for col in zip(cross(b,c),cross(c,a),cross(a,b)))
        if den<0: den=-den; num=tuple(-x for x in num)
        sl=[den*h-dot(num,n) for h,n in zip(bs,ns)]
        if min(sl)>=0: verts[tuple(F(s,den) for s in num)]={l for l,t in enumerate(sl) if t==0}
    mass=0
    m=[0,0,0]
    adj=[set() for n in ns]
    for i in range(len(ns)):
        vs=[v for v,ac in verts.items() if i in ac]
        assert len(vs)>=3
        mid=tuple(sum(col)/len(vs) for col in zip(*vs))
        edge_count=0
        for v,w in itertools.combinations(vs,2):
            js=(verts[v]&verts[w])-{i}
            if not js: continue
            assert len(js)==1
            adj[i].update(js)
            edge_count+=1
            vol=abs(det(v,w,mid))
            assert vol>0
            mass+=vol
            for q in range(3): m[q]+=vol*(v[q]+w[q]+mid[q])
        assert edge_count==len(vs)
    cs=[x/(4*mass) for x in m]
    hs=[b-dot(n,cs) for b,n in zip(bs,ns)]
    assert min(hs)>0
    return ns,hs,adj

def bil(a,b):
    return [a[0]*b[0],a[1]*b[1],a[2]*b[2],a[1]*b[2]+a[2]*b[1],a[0]*b[2]+a[2]*b[0],a[0]*b[1]+a[1]*b[0]]

def primitive(row):
    den=math.lcm(*(F(x).denominator for x in row))
    nums=[int(x*den) for x in row]
    g=reduce(math.gcd,nums,0)
    return [n//g for n in nums] if g else nums

