"""Exact verification of fourteen direct deletions and one rationalized optimized control."""
from fractions import Fraction as F
from itertools import combinations
import json
from pathlib import Path
ROOT=Path(__file__).resolve().parent
N=[(19,70,-410),(0,289,-186),(-26,-389,-2),(-6,207,-331),(13,-329,101),(1,-167,233),(-5,-263,181),(0,-73,253),(-27,-85,-443),(0,107,201),(0,181,103),(0,287,-27),(32,-394,-134),(0,18,244)]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def det(a,b,c):return dot(a,cross(b,c))
def verify(p, details=False):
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
    result=dict(faces=len(p),vertices=len(active),stable=[i for i,z in enumerate(g) if z<0],min_abs_gap=str(min(map(abs,g))))
    if details:
        result.update(centroid=list(map(str,c)),physical_margins=list(map(str,g)))
    return result
def main():
    # Optimized coordinates rounded to millionths and scaled uniformly.
    rational=[(63911, 239496, -1377488), (-1343, 954402, -619049), (-79643, -1295331, -5990), (-19757, 683868, -1098062), (10352, -994410, 467612), (10251, -993671, 466755), (-540, -241337, 857304), (-92354, -282811, -1479826), (-2386, 358610, 668306), (-863, 588967, 348361), (1374, 950566, -93817), (106984, -1329816, -445110), (-902, 64633, 820076)]
    direct=[dict(drop=d,**verify(N[:d]+N[d+1:])) for d in range(len(N))]
    control=verify(rational)
    assert control['stable']==[5,9]
    assert [r['drop'] for r in direct if len(r['stable'])==2]==[1,9,10]
    result=dict(direct=direct,optimized=dict(integer_planes=rational,**control))
    print(json.dumps(result,indent=2))
if __name__=='__main__':main()
