"""Exact continuous Euclidean exclusion for contracted polar edges."""
from fractions import Fraction as F
from itertools import combinations
from functools import cache
from math import gcd,lcm,prod
from pathlib import Path
import json
import sys
from exact import N,dot,cross,det
P=[(*n,dot(n,n)) for n in N]
@cache
def triple(A,B,C):
    a,b,c=A[:3],B[:3],C[:3];h,k,l=A[3],B[3],C[3]
    r,s,t=cross(b,c),cross(c,a),cross(a,b)
    d=dot(a,r)
    if not d:return None
    sign=1 if d>0 else -1
    return tuple(sign*(h*r[i]+k*s[i]+l*t[i]) for i in range(3))+(abs(d),)
def bounded(planes):
    for pa,pb in combinations(planes,2):
        ray=cross(pa[:3],pb[:3])
        if not any(ray):continue
        signs=[dot(q[:3],ray) for q in planes]
        if min(signs)>=0 or max(signs)<=0:return False
    return any(det(*(p[:3] for p in pp))for pp in combinations(planes,3))
@cache
def poly(planes):
    v=[]
    for ids in combinations(range(len(planes)),3):
        pp=[planes[i] for i in ids]
        vt=triple(*pp)
        if not vt:continue
        x,y,z,h=vt
        mask=0
        for j,(a,b,c,d) in enumerate(planes):
            gap=d*h-a*x-b*y-c*z
            if gap<0:break
            if not gap:mask|=1<<j
        else:
            val=tuple(F(s,h) for s in vt[:3])
            if not any(val==w for w,_ in v):v.append((val,mask))
    assert len(v)>=4
    vol=F(0);mom=[F(0)]*3
    for i in range(len(planes)):
        bit=1<<i
        face=[(w,bits) for w,bits in v if bit&bits]
        if len(face)<3:continue
        base,basemask=face[0]
        for (u,umask),(w,wmask) in combinations(face[1:],2):
            common=(umask&wmask)&~bit
            if not common or common&basemask:continue
            dv=abs(det(base,u,w))
            if not dv:continue
            vol+=dv
            for q in range(3):mom[q]+=dv*(base[q]+u[q]+w[q])
    assert vol>0
    return vol,tuple(x/(4*vol) for x in mom),tuple(min(w[k] for w,_ in v) for k in range(3)),tuple(max(w[k] for w,_ in v) for k in range(3))
def merge(ij,t):
    i,j=ij
    a,b=P[i],P[j];m,n=t.numerator,t.denominator
    v=tuple((n-m)*b[3]*x+m*a[3]*y for x,y in zip(a,b))
    g=gcd(*v)
    return tuple(k//g for k in v)
def rows(A,B,C):
    # Polarization of the squared first normal in a face-foot inequality.
    a,b,c=A[:3],B[:3],C[:3]
    aa=dot(a,b);bc=dot(b,c)
    return (C[3]*aa-A[3]*bc,*(bc*x-aa*y for x,y in zip(a,c)))
@cache
def diagonal(A,C):return rows(A,A,C)
def centralbox(U,V,I):
    # I=P_s intersect P_t, and every P_u lies between I and their union.
    vu=U[0]+V[0]-I[0];vi=I[0]
    assert vu>=vi>0
    fraction=(vu-vi)/vu;S=1<<26
    low=[];high=[]
    for q,c in enumerate(I[1]):
        low.append((S*(c+fraction*(min(U[2][q],V[2][q])-c))).__floor__())
        high.append((S*(c+fraction*(max(U[3][q],V[3][q])-c))).__ceil__())
    return low,high,S
def stable(fixed,A,B,box):
    lo,hi,S=box
    def good(row):
        return S*row[0]+sum(v*(lo[k] if v>=0 else hi[k]) for k,v in enumerate(row[1:]))>0
    st=[]
    for i,p in enumerate(fixed):
        if all(good(diagonal(p,q)) for q in (*fixed[:i],*fixed[i+1:],A,B)):
            st.append(i)
            if len(st)==2:return st
    for q in fixed:
        if not (good(diagonal(A,q)) and good(diagonal(B,q))):break
        mix=tuple(x+y for x,y in zip(rows(A,B,q),rows(B,A,q)))
        if not good(mix):break
    else:st.append(len(fixed))
    return st
def original_edges():
    verts={}
    for ids in combinations(range(14),3):
        v=triple(*(P[i] for i in ids))
        if not v:continue
        sl=[p[3]*v[3]-dot(p[:3],v[:3]) for p in P]
        if min(sl)>=0:verts[tuple(F(z,v[3]) for z in v[:3])]={i for i,x in enumerate(sl) if x==0}
    return [(i,j)for i,j in combinations(range(14),2) if sum({i,j}<=s for s in verts.values())>=2]
def interval(ij,s,t):
    fixed=tuple(p for i,p in enumerate(P) if i not in ij)
    a,b=merge(ij,s),merge(ij,t)
    U=poly((*fixed,a));V=poly((*fixed,b));I=poly((*fixed,a,b))
    return stable(fixed,a,b,centralbox(U,V,I))
def build(ij,s,t,l,out):
    f=interval(ij,s,t)
    if len(f)>=2:
        out.append([s.numerator,s.denominator,t.numerator,t.denominator,*f[:2]])
        return
    assert l<22,(ij,s,t)
    m=(s+t)/2
    build(ij,s,m,l+1,out);build(ij,m,t,l+1,out)
if __name__=='__main__':
    source=Path(__file__).with_name('intervals.json')
    generate='--build' in sys.argv
    data=json.loads(source.read_text()) if source.exists() else {}
    edges=original_edges()
    assert len(edges)==36
    for ij in edges:
        fixed=tuple(p for i,p in enumerate(P) if i not in ij)
        assert all(bounded((*fixed,P[j])) for j in ij)
        key=','.join(map(str,ij))
        if generate and key not in data:
            out=[];build(ij,F(0),F(1),0,out);data[key]=out
            tmp=source.with_suffix('.tmp');tmp.write_text(json.dumps(data,separators=(',',':')));tmp.replace(source)
            print(key,len(out),flush=True)
        elif not generate:
            prev=F(0)
            for a,b,c,d,i,j in data[key]:
                s,t=F(a,b),F(c,d)
                assert s==prev<t<=1 and interval(ij,s,t)==[i,j]
                prev=t
            assert prev==1
        poly.cache_clear();triple.cache_clear();diagonal.cache_clear()
    assert len(data)==len(edges)
    print('Verified',len(edges),'complete edge segments using',sum(map(len,data.values())),'closed subintervals.')
