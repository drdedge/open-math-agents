"""Exact trivariate Bernstein screen with all thirteen candidate faces."""
import itertools, math
import numpy as np
from sympy.polys.rings import ring
from sympy import QQ
from replay import sub, det, cross, dot as rational_dot
R,x,y,z=ring("x,y,z",QQ);ts=(x,y,z);u=x*y*z
def scalar(v):return R(v)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def matrix(f):
    if not f:return np.zeros((1,1,1),dtype=object)
    degrees=[max(idx[k] for idx in f) for k in range(3)];shape=tuple(x+1 for x in degrees);a=np.zeros(shape,dtype=object)
    den=math.lcm(*(int(c.denominator) for c in f.values()))
    for idx,c in f.items():a[idx]=int(c.numerator)*(den//int(c.denominator))
    for k,d in enumerate(degrees):
        axis=np.moveaxis(a,k,0);v=axis.copy();lc=math.lcm(*(math.comb(d,i) for i in range(d+1)))
        for i in range(d+1):axis[i]=sum(v[j]*(math.comb(i,j)*lc//math.comb(d,j)) for j in range(i+1))
    return a
def split(a,k):
    b=np.moveaxis(a,k,0);d=len(b)-1
    if d==0:return a,a
    left=[];right=[]
    for j in range(d+1):
        left.append(b[0]*(1<<(d-j)));right.append(b[-1]*(1<<(d-j)))
        b=b[1:]+b[:-1]
    return tuple(np.moveaxis(np.stack(parts),0,k) for parts in (left,right[::-1]))
def strict(a,sides):
    low=a.min()
    if low: return low>0
    # Check every stratum of the subbox that belongs to the original open cube.
    for inds in itertools.product(*([slice(None)]+([0] if l else [])+([-1] if h else []) for l,h in sides)):
        if np.max(a[inds])<=0:return False
    return True
def make(ns,bs,w,m,p,nbr):
    ds=[sub(q,p) for q in nbr];vol=det(*ds)
    # Work relative to P. N(t).d_i = -abs(det D) times the other two fractions.
    cs=[cross(ds[(i+1)%3],ds[(i+2)%3]) for i in range(3)]
    if vol>0:cs=[[-v for v in c] for c in cs]
    vol=abs(vol)
    new=[sum(ts[(i+1)%3]*ts[(i+2)%3]*cs[i][k] for i in range(3)) for k in range(3)]
    normals=[[scalar(v) for v in n] for n in ns]+[new]
    offs=[scalar(h-rational_dot(n,p)) for h,n in zip(bs,ns)]+[-vol*u]
    mass=w-vol*u
    moment=[m[k]-w*p[k]-vol*u*sum(t*d[k] for t,d in zip(ts,ds))/4 for k in range(3)]
    hs=[mass*b-dot(n,moment) for n,b in zip(normals,offs)]
    rows=[]
    for i,n in enumerate(normals):
        nn=dot(n,n)
        rows.append((i,[(j,matrix(nn*hs[j]-dot(n,nj)*hs[i])) for j,nj in enumerate(normals) if j!=i]))
    return rows
def verify(rows,depth=18):
    stats=[0,0]
    def recurse(rows,sides,level,known):
        stats[0]+=1;undecided=[]
        for face,row in rows:
            if any(f.max()<=0 for j,f in row):continue
            missing=[(j,f) for j,f in row if not strict(f,sides)]
            if missing:undecided.append((face,missing))
            else:known+=1
            if known>=2:return True
        if known==1:
            # The nearer of a mutually blocking pair clears the other plane.
            singles={face:row[0][0] for face,row in undecided if len(row)==1}
            if any(singles.get(j)==i for i,j in singles.items()):return True
        if level>=depth or known+len(undecided)<2:
            stats[1]+=1;return False
        axis=level%3
        halves=[(i,[(j,split(f,axis)) for j,f in row]) for i,row in undecided]
        for h in (0,1):
            new=list(sides);l,r=sides[axis];new[axis]=(l,True) if h==0 else (True,r)
            if not recurse([(i,[(j,pair[h]) for j,pair in row]) for i,row in halves],new,level+1,known):return False
        return True
    return recurse(rows,[(False,False)]*3,0,0),stats
