"""Exact subdivision of five-vertex sign chambers."""
from pathlib import Path
from functools import cache
from fractions import Fraction
from itertools import combinations,groupby
from math import gcd,lcm
import sys,json
D=Path(__file__).resolve().parent
research=D.parent
sys.path.insert(0,str(research/'thirteen-four-edge-fractions'))
sys.path.insert(0,str(D))
from five_bounds import build
from interval_bounds import sandwich,four_replay,dot,moments

sys.path.insert(0,str(research/'thirteen-four-cone-cuts'))
from cone import cells

def prep(ij,grid,removed_count=5):
    ns=[n for i,n in enumerate(sandwich.base.N) if i not in ij];bs=[dot(n,n) for n in ns]
    pts,W,M=sandwich.base.geom(ns,bs);vs=list(pts);faces=list(pts.values())
    adj={i:[j for j in range(20) if i!=j and len(faces[i]&faces[j])==2] for i in range(20)}
    raw=four_replay.plane_rays(vs,removed_count=removed_count)
    s=lcm(*(x.denominator for v in vs for x in v));iv=[tuple(int(x*s) for x in v)+(s,) for v in vs]
    return ns,faces,adj,moments(ns,bs,pts,W,M,grid),raw,iv,s*grid

def certify(control,mask,depth,budget,use_blockers=False):
    ns,faces,adj,data,raw,iv,scale=control
    group=tuple(i for i in range(20) if 1<<i&mask)
    check,edges=build(ns,faces,adj,group,data,use_blockers)
    gaps=[tuple(dot(ray,v) for v in iv)+tuple(ray[:3])+(-ray[3]*scale,) for ray,(pos,neg) in sorted(raw.items()) if pos&~mask==0 and neg&mask==0]
    initial=cells(gaps)
    grid=data[-1]
    @cache
    def tipbounds(g):
        return tuple((x*grid//d,-(-x*grid//d)) if d else None for i,j in edges for x,d in [(g[i],g[i]-g[j])])
    @cache
    def norm(g):return sum(abs(x) for x in g[:20])
    @cache
    def midpoint(u,v):
        nu,nv=norm(u),norm(v)
        vals=[a*nv+b*nu for a,b in zip(u,v)]
        d=gcd(*vals);return tuple(z//d for z in vals)
    @cache
    def distance(u,v):
        nu,nv=norm(u),norm(v)
        return Fraction(sum(abs(a*nv-b*nu) for a,b in zip(u[:20],v[:20])),nu*nv)
    boxes=0

    def visit(rays,level):
        nonlocal boxes
        boxes+=1
        t=list(zip(*(tipbounds(g) for g in rays)))
        if any(all(z is None for z in zs) for zs in t):return True
        lo=tuple(min(z[0] for z in zs if z is not None) for zs in t)
        hi=tuple(max(z[1] for z in zs if z is not None) for zs in t)
        if check(lo,hi,rays):return True
        if level==depth or boxes>=budget:return False
        i,j=max(combinations(range(4),2),key=lambda pair:distance(rays[pair[0]],rays[pair[1]]))
        mid=midpoint(rays[i],rays[j])
        for k in (i,j):
            c=rays[:];c[k]=mid
            if not visit(c,level+1):return False
        return True
    ok=all(visit([gaps[i] for i in c],0) for c in initial)
    return int(ok),boxes,len(initial)
