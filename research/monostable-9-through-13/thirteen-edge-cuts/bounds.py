"""Exact independent edge-fraction box bounds on removed moments."""
from itertools import combinations,product
from math import lcm
from pathlib import Path
import importlib.util
import json
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
geometry_file = Path(__file__).resolve().parents[1] / "thirteen-oblique-cuts/replay.py"
spec = importlib.util.spec_from_file_location("oblique_vertex_geometry", geometry_file)
geometry = importlib.util.module_from_spec(spec)
spec.loader.exec_module(geometry)
N, dot, cross = geometry.N, geometry.dot, geometry.cross
sub, det, geom = geometry.sub, geometry.det, geometry.geom

def volume(A,B,C,D):
    return det(sub(B,A),sub(C,A),sub(D,A))
def moments(ns,bs,pts,w,m,grid=16):
    # Single integral grid for all old vertices and dyadic edge points.
    den=lcm(*(x.denominator for p in pts for x in p))
    points=[tuple(int(x*den*grid) for x in p) for p in pts]
    assert w*(den*grid)**3==int(w*(den*grid)**3)
    W=int(w*(den*grid)**3); M=[4*x*(den*grid)**4 for x in m]
    assert all(int(x)==x for x in M)
    M=list(map(int,M));bs=[h*den*grid for h in bs]
    # Original inequalities L(c)>0 for projection of i to clear j.
    criteria=[]
    for i,n in enumerate(ns):
        nn=dot(n,n);row=[]
        for j,v in enumerate(ns):
            if i==j:continue
            nv=dot(n,v)
            row.append((nn*bs[j]-nv*bs[i],tuple(nv*x-nn*y for x,y in zip(n,v))))
        criteria.append(row)
    return points,W,M,criteria,grid

def verify(ns,faces,adj,i,j,data,depth):
    pts,W,M,criteria,grid=data
    ifaces=faces[i]&faces[j];two=sorted(ifaces)
    tails=[i,i,j,j];ends=[next(s for s in adj[t] if s not in (i,j) and f in faces[s]) for t in (i,j) for f in two]
    gridpts=[]
    for t,s in zip(tails,ends):
        gridpts.append([tuple((x*(grid-k)+y*k)//grid for x,y in zip(pts[t],pts[s])) for k in range(grid+1)])
    # Node labels 0=A, 1=B, 2=U, 3=V, 4=S, 5=T.  For a physical plane
    # the six points form a triangular prism with U-S and V-T in its side faces.
    tensors=[]
    for simplex in ((0,2,3,1),(2,3,1,4),(3,1,4,5)):
        tensors.append(simplex)
    active={}
    for k in faces[i]|faces[j]:
        ids=[2+u for u,(a,b) in enumerate(zip(tails,ends)) if k in faces[a]&faces[b]]
        assert len(ids)==2
        active[k]=ids
    count=0
    def check(lo,hi):
        nonlocal count
        count+=1
        choices=[[pts[i]],[pts[j]]]+[[z[l],z[h]] for z,l,h in zip(gridpts,lo,hi)]
        bounds=[]
        for simplex in tensors:
            cloud=[choices[t] for t in simplex]
            ds=[volume(*v) for v in product(*cloud)];low,high=min(ds),max(ds)
            bounds.append((cloud,max(0,low,-high),max(-low,high)))
        def clear(b,v):
            value=4*b*W+dot(v,M)
            for cloud,wl,wh in bounds:
                h=4*b+sum(max(dot(v,p) for p in pair) for pair in cloud)
                value-=max(wl*h,wh*h)
            return value>0
        stable=0
        for k,row in enumerate(criteria):
            if not all(clear(*q) for q in row):continue
            if k in active:
                s,t=active[k];a=choices[s][-1];b=choices[t][-1];v=cross(ns[k],sub(b,a))
                off=-dot(v,a)
                sides=[dot(v,pts[z])+off for z in (i,j) if k in faces[z]]
                assert min(sides)*max(sides)>=0
                cutside=max(sides,key=abs)
                if cutside==0:continue
                if cutside>0:off=-off;v=tuple(-x for x in v)
                if not clear(off,v):continue
            stable+=1
            if stable==2:return True
        return False
    def dfs(lo,hi,level):
        if check(lo,hi):return True
        if level==depth:return False
        k=level%4;mid=(lo[k]+hi[k])//2;assert lo[k]<mid<hi[k]
        return dfs(lo,hi[:k]+[mid]+hi[k+1:],level+1) and dfs(lo[:k]+[mid]+lo[k+1:],hi,level+1)
    return dfs([0]*4,[grid]*4,0),count

def base_control(ij):
    ns=[n for i,n in enumerate(N) if i not in ij];bs=[dot(n,n) for n in ns]
    pts,w,m=geom(ns,bs);faces=list(pts.values())
    adj={i:[j for j in range(len(pts)) if i!=j and len(faces[i]&faces[j])==2] for i in range(len(pts))}
    return ns,bs,pts,faces,adj,moments(ns,bs,pts,w,m)
