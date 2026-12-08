"""Check quadratic edge averages against local planar integrals on centered solids."""
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations,combinations_with_replacement
import sys,json
root=Path(__file__).resolve().parent.parent
from importlib.util import spec_from_file_location,module_from_spec
source=root/'ten-edge-covariance'/'replay.py'
sp=spec_from_file_location('edge_first',source);first=module_from_spec(sp);sp.loader.exec_module(first)
def average_product(a,b):
    n=len(a)
    return (sum(a)*sum(b)+sum(x*y for x,y in zip(a,b)))/(n*(n+1))
def check(path):
    _,raw=json.loads(path.read_text());A,H,cent,E=first.geometry(raw)
    verts={}
    for i,j,k in combinations(range(10),3):
        b,c,d=A[i],A[j],A[k];den=first.det(b,c,d)
        if not den:continue
        z=first.frac(tuple(map(sum,zip(first.cross(b,c),first.cross(c,d),first.cross(d,b)))),den)
        sl=[1-first.dot(a,z)for a in A]
        if min(sl)>=0:verts[z]={t for t,s in enumerate(sl)if not s}
    edges={}
    for z,y in combinations(verts,2):
        inter=verts[z]&verts[y]
        if len(inter)==2:edges[tuple(sorted(inter))]=(z,y)
    assert set(edges)==set(E)
    factors=[(F(1),(0,0,0)),(F(0),(1,0,0)),(F(0),(0,1,0)),(F(0),(0,0,1))]
    def value(f,z):return f[0]+first.dot(f[1],z)
    for fa,fb in combinations_with_replacement(factors,2):
        lhs=[[F(0)]*3 for _ in A];side=[F(0)]*3
        for (i,j),(x,y) in edges.items():
            w=E[i,j][0]/3*average_product([value(fa,x),value(fa,y)],[value(fb,x),value(fb,y)])
            for k in range(3):
                f=w*(A[j][k]-A[i][k]);lhs[i][k]+=f;lhs[j][k]-=f
        for i,a in enumerate(A):
            I=F(0);total=F(0);y=cent[i]
            for edge,(u,v)in edges.items():
                if i not in edge:continue
                vol=abs(first.det(y,u,v))/6;total+=vol
                I+=vol*average_product([value(fa,z)for z in (y,u,v)],[value(fb,z)for z in (y,u,v)])
            mass=H[i]/3;T=mass*I/total;S=mass*value(fa,y);B=mass*value(fb,y)
            coeff=fa[0]*B+fb[0]*S-4*T
            for k in range(3):
                assert lhs[i][k]==fa[1][k]*B+fb[1][k]*S+coeff*a[k]
    print(path.stem,'ten basis products verified on every facet and coordinate',flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use Python with assertions enabled')
    for t in [324,341,707,712,713,715,716,717,718]:check(first.lib/'inputs'/f'{t}.json')
