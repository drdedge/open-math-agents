"""Exact affine-density centroid polygon and monotone boundary feasibility."""
from math import gcd,lcm
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def dot(a,b):return a[0]*b[0]+a[1]*b[1]
def cycle(q):return zip(q,q[1:]+q[:1])
def canonical(x,y,w):
    assert w
    g=gcd(gcd(x,y),w)*(1 if w>0 else -1)
    return (x//g,y//g,w//g)
def setup(base):
    scale=lcm(*(v.denominator for p in base for v in p))
    q=[tuple(int(v*scale) for v in p) for p in base]
    A=sum(det(a,b) for a,b in cycle(q))
    if A<0:q.reverse();A=-A
    assert A>0
    mx=my=xx=xy=yy=0
    for (x,y),(u,v) in cycle(q):
        w=x*v-y*u
        mx+=w*(x+u);my+=w*(y+v)
        xx+=w*(x*x+u*u+(x+u)**2);yy+=w*(y*y+v*v+(y+v)**2)
        xy+=w*(x*y+u*v+(x+u)*(y+v))
    # Centroids for the extremal densities f(q) = h - normal.q.
    K=[]
    for a,b in cycle(q):
        nx,ny=b[1]-a[1],a[0]-b[0];h=det(a,b)
        w=12*A*h-4*(nx*mx+ny*my)
        assert w>0
        K.append(canonical(4*h*mx-nx*xx-ny*xy,4*h*my-nx*xy-ny*yy,w))
    return q,K
def clip(poly,line):
    nx,ny,h=line;out=[]
    vals=[h*w-nx*x-ny*y for x,y,w in poly]
    for j,a in enumerate(poly):
        i=j-1;b=poly[i];c=vals[j];d=vals[i]
        if c*d<0:out.append(canonical(*(d*x-c*y for x,y in zip(a,b))))
        if c>=0:out.append(a)
    return out
def search(base):
    q,K=setup(base);n=len(q);rules=[]
    for a,b in cycle(q):
        d=(b[0]-a[0],b[1]-a[1])
        pair=[(*d,dot(a,d)),(-d[0],-d[1],-dot(b,d))]
        rules.append([row if any(row[0]*x+row[1]*y<=row[2]*w for x,y,w in K) else None for row in pair])
    for root in range(n):
        others=rules[root+1:]+rules[:root]
        for ascending in range(n):
            cuts=[r[int(j>=ascending)] for j,r in enumerate(others)]
            if None in cuts:continue
            region=K
            for cut in cuts:
                region=clip(region,cut)
                if not region:break
            if region:return root,ascending,region
    return None
