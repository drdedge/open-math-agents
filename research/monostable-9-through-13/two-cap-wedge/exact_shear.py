"""Decide the existence of a common shear by exact planar convex quadratic minimization."""
from pathlib import Path
from fractions import Fraction as F
from math import ceil
import json
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return a[0]*b[1]-a[1]*b[0]
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(a,t):return tuple(x*t for x in a)
def sub(a,b):return add(a,scale(b,-1))
def geom(rec):
    den=rec['den'];B=[tuple(F(x,den)for x in p) for p in rec['polygon']]
    nxt=lambda B:B[1:]+B[:1]
    v=tuple(F(x,den) for x in rec['slope'])
    E=[sub(b,a)for a,b in zip(B,nxt(B))]
    assert all(cross(e,sub(x,p))>=0 for e,p in zip(E,B)for x in B)
    assert all(cross(e,f)>0 for e,f in zip(E,nxt(E)))
    area=[cross(a,b)for a,b in zip(B,nxt(B))];A=sum(area);assert A>0
    c=tuple(sum(w*(p[k]+q[k])for w,p,q in zip(area,B,nxt(B)))/(3*A)for k in range(2))
    P=[sub(p,c)for p in B];assert min(1+dot(v,p)for p in P)>0
    C=[[sum(cross(p,q)*((p[i]+q[i])*(p[j]+q[j])+p[i]*p[j]+q[i]*q[j])for p,q in zip(P,nxt(P)))/(12*A) for j in range(2)] for i in range(2)]
    shift=tuple(dot(row,v)for row in C);a=scale(v,-1/(1+dot(v,shift)))
    normals=[(e[1],-e[0])for e in E]
    u=[scale(n,1/dot(n,sub(p,shift)))for n,p in zip(normals,P)]
    assert all(1-dot(a,sub(p,shift))>0 for p in P)
    return u,a
def clip(poly,h):
    if not poly:return []
    x,y,b=h;ds=[x*p+y*q-b for p,q in poly]
    if max(ds)<=0:return poly
    if min(ds)>0:return []
    result=[]
    for i,(p,s)in enumerate(zip(poly,ds)):
        q=poly[(i+1)%len(poly)];t=ds[(i+1)%len(poly)]
        if s<=0:result.append(p)
        if s*t<0:result.append(add(p,scale(sub(q,p),s/(s-t))))
    return result

def closest(P,z):
    if not P:return None
    if len(P)>2:
        turns=[cross(sub(q,p),sub(z,p)) for p,q in zip(P,P[1:]+P[:1])]
        if min(turns)>=0 and max(turns)>0:return F(0),z
    best=None
    for p,q in zip(P,P[1:]+P[:1]):
        d=sub(q,p);dd=dot(d,d);s=0 if not dd else min(1,max(0,dot(sub(z,p),d)/dd));v=add(p,scale(d,s));delta=sub(v,z);v2=dot(delta,delta)
        if best is None or v2<best[0]:best=v2,v
    return best
def inside(P,circle):
    z,r2=circle
    z0=closest(P,z)
    return z0[1] if z0 is not None and z0[0]<r2 else None
def lens(P,c0,c1):
    a,A=c0;b,B=c1
    # q_a(x)-q_b(x)=2(b-a).x+|a|²-|b|²-A+B is affine.
    c=scale(sub(b,a),2);h=dot(b,b)-dot(a,a)+A-B
    for z,r2,sign in [(a,A,-1),(b,B,1)]:
        half=clip(P,(*scale(c,sign),sign*h))
        v=inside(half,(z,r2))
        if v is not None:return v
def solve(rec):
    U,a=geom(rec);n=len(U);L=1+ceil(max(sum(map(abs,u)) for u in U)+sum(map(abs,a)))
    box=[tuple(map(F,p)) for p in [(-L,-L),(L,-L),(L,L),(-L,L)]]
    stable=[i for i,u in enumerate(U)if max(dot(u,v)for j,v in enumerate(U)if i!=j)<dot(u,u)]
    strips=[]
    for i in stable:
        u=U[i];threshold=dot(u,u)-dot(u,a)
        strips.append([(*u,-threshold),(*scale(u,-1),-threshold)])
    regcount=0;disks=[(sub(scale(u,F(1,2)),a),dot(u,u)/4)for u in U]+[(scale(a,F(-1,2)),dot(a,a)/4)]
    def regions(P,items):
        if not P:return
        if not items:yield P;return
        for h in items[0]:yield from regions(clip(P,h),items[1:])
    for omit in [None]+list(range(len(strips))):
        for P in regions(box,[h for i,h in enumerate(strips) if i!=omit]):
            regcount+=1
            for ds in disks:
                v=inside(P,ds)
                if v is None:continue
                if omit is None:return v,stable,regcount
                for z,r2 in disks:
                    v=lens(P,ds,(scale(z,-1),r2))
                    if v is not None:return v,stable,regcount
    return None,stable,regcount
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions for replay.')
    rows=json.loads(Path(__file__).with_name('all_shears.json').read_text());assert len(rows)==36
    for i,r in enumerate(rows):
        m,st,num=solve(r);assert m is None
        U,a=geom(r);m=tuple(F(z,r['den']) for z in r['shear'])
        t=F(1,r['vertical_reciprocal'])
        normals=[(*u,0) for u in U]+[(*add(a,m),t),(*sub(a,m),-t)]
        gaps=[max(dot(u,v)-dot(u,u) for j,v in enumerate(normals) if j!=i) for i,u in enumerate(normals)]
        assert all(z!=0 for z in gaps)
        assert [j for j,z in enumerate(gaps) if z<0]==r['stable'] and len(r['stable'])==2
        print(i,'exact minimum two across all shears and heights; attaining labels',r['stable'],flush=True)
