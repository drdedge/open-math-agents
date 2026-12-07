"""Rational replay of all ten-plane deletions and all x-axis stretches."""
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter

N=[(19,70,-410),(0,289,-186),(-26,-389,-2),(-6,207,-331),(13,-329,101),(1,-167,233),(-5,-263,181),(0,-73,253),(-27,-85,-443),(0,107,201),(0,181,103),(0,287,-27),(32,-394,-134),(0,18,244)]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def det(a,b,c):return dot(a,cross(b,c))
H=[dot(n,n) for n in N]
def mask(ids):return sum(1<<i for i in ids)
# Every extreme ray of a pointed three-dimensional recession cone is orthogonal to two planes.
recession=[]
for a,b in combinations(N,2):
    w=cross(a,b)
    if not any(w):continue
    for sign in [-1,1]:
        recession.append(mask(i for i,n in enumerate(N) if sign*dot(n,w)>0))
points={}
for ids in combinations(range(14),3):
    a,b,c=(N[i] for i in ids)
    d=det(a,b,c)
    if not d:continue
    cols=(cross(b,c),cross(c,a),cross(a,b))
    v=tuple(Q(sum(H[i]*col[k] for i,col in zip(ids,cols)),d) for k in range(3))
    sl=[h-dot(n,v) for n,h in zip(N,H)]
    points[v]=(mask(i for i,t in enumerate(sl) if t<0),mask(i for i,t in enumerate(sl) if t==0))

assert all(f.bit_count() == 3 for _, f in points.values())

def centered(ids):
    assert any(det(N[i],N[j],N[k]) for i,j,k in combinations(ids,3))
    m=mask(ids)
    if any(not m&r for r in recession):return
    vs=[(v,m&faces) for v,(outside,faces) in points.items() if not m&outside and (m&faces).bit_count()>=3]
    total=0
    mom=[0]*3
    for i in ids:
        face=[(v,f) for v,f in vs if 1<<i&f]
        assert len(face)>=3
        anchor=face[0][0]
        for (v,f),(u,g) in combinations(face[1:],2):
            if (f&g).bit_count()<2:continue
            six=abs(det(anchor,v,u))
            total+=six
            for k in range(3):mom[k]+=six*(anchor[k]+v[k]+u[k])
    cen=[s/(4*total) for s in mom]
    off=[H[i]-dot(N[i],cen) for i in ids]
    assert min(off)>0
    return off

def audit(ids,off,axis=0):
    # A normal a_i=n_i/h_i about the new centroid is stable in its
    # relative interior iff a_i^T diag(t,1,1) (a_j-a_i)<0 for all j!=i.
    changes={}
    initial=0
    for ii,i in enumerate(ids):
        lo=0;hi=None
        for jj,j in enumerate(ids):
            if ii==jj:continue
            c=[N[i][k]*(N[j][k]*off[ii]-N[i][k]*off[jj]) for k in range(3)]
            slope=c[axis];bias=sum(c)-slope
            if slope<0:lo=max(lo,-bias/slope)
            elif slope>0:
                bound=-bias/slope
                hi=bound if hi is None else min(hi,bound)
            elif bias>=0:hi=0;break
        if hi is not None and hi<=lo:continue
        if lo==0:initial+=1
        else:changes.setdefault(lo,[0,0])[0]+=1
        if hi is not None:changes.setdefault(hi,[0,0])[1]+=1
    minimum=initial
    for t,(starts,ends) in sorted(changes.items()):
        initial-=ends
        minimum=min(minimum,initial)
        initial+=starts
    return minimum

if __name__=='__main__':
    counts=[Counter() for k in range(3)]
    unbounded=0
    for ids in combinations(range(14),10):
        off=centered(ids)
        if off is None:unbounded+=1;continue
        for k in range(3):
            n=audit(ids,off,k)
            counts[k][n]+=1
            if n<2:print(ids,k,n,flush=True)
    print('unbounded',unbounded,'distributions',counts)
