"""Independently replay the two sheared controls over the rationals."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json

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
    return c,dict(faces=len(p),vertices=len(active),stable=[i for i,z in enumerate(g) if z<0],min_abs_gap=str(min(map(abs,g))))

def report(pts,target):
    from math import isqrt
    c,result=verify(pts)
    Y=[tuple(F(nj,dot(n,n)-dot(n,c)) for nj in n) for n in pts]
    def angular_bin(i,j):
        u,v=Y[i],Y[j];d=[b-a for a,b in zip(u,v)]
        n=dot(u,d);q=n*n/(dot(u,u)*dot(d,d))
        scale=10**9
        v=isqrt(q.numerator*scale**2//q.denominator)
        if n<0:v=-v-1
        return v
    g=[[angular_bin(i,j) if i!=j else -10**15 for j in range(13)] for i in range(13)]
    rivals=sorted([j for j in range(13) if j!=target],key=lambda j:-g[target][j])
    i=target;j=rivals[0]
    assert g[i][j]>g[i][rivals[1]]+1
    return dict(faces=result['faces'],stable=result['stable'],target=i,nearest=j,
                target_gap_bin=g[i][j],runner_up_gap_bin=g[i][rivals[1]],
                rival_blockers=[h for h in range(13) if g[j][h]>=0],
                rival_reverse_gap_bin=g[j][i],unit='1e-9')
if __name__=='__main__':
    R=json.loads(Path(__file__).with_name('near_transition.json').read_text())
    q=report(R['feet'],R['result']['target'])
    assert q==R['result']; assert len(q['stable'])==2
    print(q)
