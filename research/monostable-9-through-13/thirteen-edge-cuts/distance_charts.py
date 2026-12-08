"""Two ordered endpoint charts for coplanar edge cuts."""
import json,math,itertools
from pathlib import Path
from sympy.polys.rings import ring
from sympy import ZZ
import numpy as np
from bounds import dot,cross,det,sub
from cut_bernstein import split,strict
R,x,y,r=ring('x,y,r',ZZ)
def tensor(f):
    if not f:return np.zeros((1,1,1),dtype=object)
    deg=[max(idx[k] for idx in f) for k in range(3)];a=np.zeros(tuple(s+1 for s in deg),dtype=object)
    for idx,c in f.items():a[idx]=int(c)
    for k,n in enumerate(deg):
        ax=np.moveaxis(a,k,0);v=ax.copy();lc=math.lcm(*(math.comb(n,i) for i in range(n+1)))
        for i in range(n+1):ax[i]=sum(v[j]*(math.comb(i,j)*lc//math.comb(n,j)) for j in range(i+1))
    g=math.gcd(*a.flat)
    if g>1:a//=g
    return a
def make(ns,bs,faces,adj,i,j,data):
    pts,W,M,criteria,grid=data;A=pts[i];B=pts[j];two=sorted(faces[i]&faces[j]);ends=[next(q for q in adj[p] if q not in (i,j) and f in faces[q]) for p in (i,j) for f in two]
    e1,e2=[sub(pts[q],A) for q in ends[:2]];e3=sub(B,A);s,t=[sub(pts[q],B) for q in ends[2:]]
    z0=det(e1,e2,e3);sg=1 if z0>0 else -1;z=abs(z0)
    c1,c2,c3=[tuple(sg*v for v in c) for c in (cross(e2,e3),cross(e3,e1),cross(e1,e2))]
    assert dot(c2,s)==dot(c1,t)==0
    def frac(vec,dual,v):
        alpha,beta=dot(dual,vec),dot(c3,vec);g=math.gcd(z,alpha,beta)
        return (z//g)*v*r,alpha//g+(beta//g)*v*(1-r)
    sn,sd=frac(s,c1,x);tn,td=frac(t,c2,y)
    n=[-(p*y+q*x+k*x*y*(1-r)) for p,q,k in zip(c1,c2,c3)];h=dot(n,A)-z*x*y
    U=tuple(a+x*k for a,k in zip(A,e1));V=tuple(a+y*k for a,k in zip(A,e2))
    v1=z*x*y
    def orient(f):
        s=sum(c*2**(4-sum(p)) for p,c in f.items());assert s
        if s<0:f=-f
        assert tensor(f).min()>=0
        return f
    v2=orient(det(sub(U,B),sub(V,B),s))*sn
    v3=orient(det(sub(V,B),s,t))*sn*tn
    # v1, v2/sd, v3/(sd*td) are the sixfold simplex volumes.
    common=sd**2*td**2;mass=(W-v1)*common-v2*sd*td**2-v3*sd*td
    C=[]
    for k in range(3):
        p1=A[k]+U[k]+V[k]+B[k]
        p2=sd*(U[k]+V[k]+2*B[k])+sn*s[k]
        p3=sd*td*(V[k]+3*B[k])+sn*td*s[k]+tn*sd*t[k]
        C.append((M[k]-v1*p1)*common-v2*td**2*p2-v3*p3)
    ind=next(iter(faces[i]));scale=dot(ns[ind],A)//bs[ind]
    normals=list(ns)+[n];offs=[v*scale for v in bs]+[h]
    H=[4*mass*b-dot(n,C) for n,b in zip(normals,offs)]
    rows=[(i,[(j,tensor(dot(n,n)*H[j]-dot(n,v)*H[i])) for j,v in enumerate(normals) if j!=i]) for i,n in enumerate(normals)]
    return rows,[tensor(sd-sn),tensor(td-tn)]
def run(rows,phys,depth=21):
    count=0
    def dfs(rows,phys,sides,level,known):
        nonlocal count
        count+=1
        if any(a.max()<0 for a in phys):return True
        pending=[]
        for i,row in rows:
            if any(a.max()<=0 for j,a in row):continue
            missing=[(j,a) for j,a in row if not strict(a,sides)]
            if not missing:
                known+=1
                if known==2:return True
            else:pending.append((i,missing))
        if known==1:
            pairs={i:r[0][0] for i,r in pending if len(r)==1}
            if any(pairs.get(j)==i for i,j in pairs.items()):return True
        if level==depth or known+len(pending)<2:return False
        k=level%3;halves=[(i,[(j,split(a,k)) for j,a in row]) for i,row in pending];pp=[split(a,k) for a in phys]
        for side in (0,1):
            bounds=list(sides);lo,hi=sides[k];bounds[k]=(lo,True) if side==0 else (True,hi)
            if not dfs([(i,[(j,a[side]) for j,a in row]) for i,row in halves],[a[side] for a in pp],bounds,level+1,known):return False
        return True
    return dfs(rows,phys,[(False,True),(False,True),(False,True)],0,0),count
