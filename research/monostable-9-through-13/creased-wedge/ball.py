"""Exact minimum strict stable count over arbitrary common shear and vertical scale."""
import sys,itertools,math
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from models import geometry,F
from geometry import bil,primitive
def dot(a,b):return a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
def cross(a,b):return a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]
def rows(G):
    ns,hs,adj=G;out=[]
    for i,n in enumerate(ns):
        row=[]
        for j in sorted(adj[i]):
            xx,yy,zz,yz,xz,xy=bil(n,[hs[i]*y-hs[j]*x for x,y in zip(n,ns[j])])
            row.append(tuple(primitive([xx+yy-zz,xz,yz,xx+yy+zz])))
        out.append(row)
    return out
def projections(planes):
    yield (0,0,0),1
    for a in planes:
        yield tuple(-a[3]*x for x in a[:3]),dot(a,a)
    for a,b in itertools.combinations(planes,2):
        k=cross(a,b);d=dot(k,k)
        if d:yield cross(tuple(b[3]*s-a[3]*t for s,t in zip(a,b)),k),d
    for a,b,c in itertools.combinations(planes,3):
        u,v,w=cross(b,c),cross(c,a),cross(a,b);d=dot(a,u)
        if d:
            sign=1 if d<0 else -1
            yield tuple(sign*(a[3]*x+b[3]*y+c[3]*z)for x,y,z in zip(u,v,w)),abs(d)
def check(G):
    faces=rows(G);normals=set()
    for row in faces:
        for v in row:
            if any(v[:3]):normals.add(v if next(x for x in v if x)>0 else tuple(-x for x in v))
    count=0;best=len(faces)+1;witness=None
    for n,d in projections(sorted(normals)):
        if dot(n,n)>=d*d:continue
        count+=1;stable=0
        for row in faces:
            if all(dot(v,n)+d*v[3]<0 for v in row):
                stable+=1
                if stable>=best:break
        if stable<best:
            best=stable;g=math.gcd(d,*n);witness=([x//g for x in n],d//g)
    return best,witness,len(normals),count
