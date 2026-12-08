"""Verify explicit capped convex combinations for two oppositely traversed planar arcs."""
from fractions import Fraction as F
from functools import cache
from math import lcm
from verify_cap import N,pairs,forms
@cache
def seq(t):
    c,s=1/(1+t*t),t/(1+t*t)
    pts=[(F(1),F(0))]
    for k in range(10):
        x,y=pts[-1];pts.append((c*x-s*y,s*x+c*y))
    return pts
def labels(tree,arm,r=0,limit=5,flat=()):
    dep=[0];branch=[0]
    for i,p in enumerate(tree,1):
        dep.append(dep[p]+1);branch.append(i if dep[i]==r+1 else branch[p])
    assert type(r)is int and r>=0 and dep[arm]==r+1
    assert all(type(f)is int and f>r for f in flat) and len(set(flat))==len(flat)
    assert type(limit)is int and 0<limit<=10
    eff=lambda d:min(limit,max(0,d-r-sum(f<=d for f in flat)))
    return [eff(d) if b==arm else -eff(d) for d,b in zip(dep,branch)]
def pts(tree,z):
    a,b=F(z['t']),F(z['u']);nodes=labels(tree,z['arm'],z.get('r',0),z.get('limit',5),z.get('flat',()))
    return [seq(a)[k] if k>=0 else seq(-b)[-k] for k in nodes]
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def bary(a,b,c):
    sub=lambda x,y:tuple(i-j for i,j in zip(x,y))
    aa,bb,q=sub(a,c),sub(b,c),sub((F(-1,3),F(0)),c)
    den=det(aa,bb)
    if not den:return None
    v,w=det(q,bb)/den,det(aa,q)/den
    return (v,w,1-v-w)
def verify(tree,z):
    points=pts(tree,z)
    scale=lcm(*(u.denominator for p in points for u in p));iv=[tuple(int(u*scale) for u in p) for p in points]
    gram=[sum(x*y for x,y in zip(iv[a],iv[b]))*(1+(a!=b)) for a,b in pairs]
    assert all(sum(c*x for c,x in zip(row,gram))>=0 for row in forms(tree,-1))
    verts=[]
    for a,b,c in z['triples']:
        assert len({a,b,c})==3 and all(type(k)is int and 0<k<N for k in (a,b,c))
        verts.append(tuple((10*points[a][j]+10*points[b][j]+7*points[c][j])/27 for j in [0,1]))
    xyz=bary(*verts);assert xyz is not None and min(xyz)>=0 and sum(xyz)==1
    assert all(sum(z*v[j] for z,v in zip(xyz,verts))==-points[0][j]/3 for j in (0,1))
