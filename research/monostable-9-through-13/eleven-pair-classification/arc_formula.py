from fractions import Fraction as F
from functools import cache
@cache
def arc():
    t=F(731,1000)
    c,s=1/(1+t*t),t/(1+t*t)
    v=[(F(1),F(0))]
    for k in range(5):
        x,y=v[-1];v.append((c*x-s*y,s*x+c*y))
    def det(a,b):return a[0]*b[1]-a[1]*b[0]
    def sub(a,b):return tuple(x-y for x,y in zip(a,b))
    a,b,z=(v[i] for i in (1,2,5));d=(F(-1,3),F(0))
    den=det(sub(a,z),sub(b,z))
    l,m=det(sub(d,z),sub(b,z))/den,det(sub(a,z),sub(d,z))/den
    w=1-l-m
    assert 0<=l<=F(10,27) and 0<=m<=F(10,27) and 0<=w/3<=F(10,27)
    assert all(l*a[i]+m*b[i]+w*z[i]==d[i] for i in (0,1))
    return v,(l,m,w)
def construct(par,labels):
    n=len(par)+1
    assert len(set(labels))==len(labels) and all(type(i)is int and 0<=i<n for i in labels)
    if 0 not in labels:
        pts=[(F(1),F(0))]+[(F(0),F(0))]*(n-1)
        ws={}
        for i in labels:
            chosen=[k for k in range(1,n) if i!=k][:3]
            if len(chosen)<3:return None
            ws[i]=[F(1,3) if k in chosen else F(0) for k in range(n)]
        return pts,ws
    paths=[[0]]
    for i,p in enumerate(par,1):paths.append([*paths[p],i])
    ds=[len(q)-1 for q in paths]
    for r in range(max(ds)+1):
        cut={i for i in labels if r<ds[i]<r+5}
        live=[not cut.intersection(q) for q in paths]
        ds1=[max(0,d-r) for d in ds]
        tail=[i for i in range(n) if live[i] and ds1[i]>=5]
        if len(tail)<3:continue
        v,(l,m,w)=arc()
        points=[v[min(5,ds1[i])] if live[i] else (F(0),F(0)) for i in range(n)]
        root=[F(0)]*n
        for d,z in [(1,l),(2,m)]:
            k=next(k for k in range(n) if ds1[k]==d and live[k]);root[k]=z
        for i in tail[:3]:root[i]=w/3
        ws={}
        for i in labels:
            if live[i] and ds1[i]>=5:
                from twoarc import det
                sub=lambda a,b:tuple(x-y for x,y in zip(a,b))
                a,b,z=v[0],v[1],v[5]
                aa,bb,q=sub(a,z),sub(b,z),sub(tuple(-u/3 for u in z),z)
                den=det(aa,bb);l1,l2=det(q,bb)/den,det(aa,q)/den
                weights=[F(0)]*n;weights[0]=l1
                first=next(k for k in range(n) if live[k] and ds1[k]==1)
                weights[first]=l2
                for k in [k for k in tail if k!=i][:2]:weights[k]=(1-l1-l2)/2
                assert all(0<=w<=F(10,27) for w in weights)
                ws[i]=weights
            elif live[i]:ws[i]=root
            else:
                weights=[3*s/4 for s in root]
                weights[0]+=F(1,4);ws[i]=weights
        return points,ws
    return None

def check(par,labels,witness,forms,pairs):
    from math import lcm
    points,ws=witness
    assert len(points)==len(par)+1 and points[0]==(1,0)
    g=lcm(*(u.denominator for p in points for u in p));pts=[tuple(int(g*u) for u in p) for p in points]
    gram=[(1+(i!=j))*sum(a*b for a,b in zip(pts[i],pts[j])) for i,j in pairs]
    assert all(sum(u*v for u,v in zip(row,gram))>=0 for row in forms(par,-1))
    for i in labels:
        w=ws[i];assert len(w)==len(points) and w[i]==0 and sum(w)==1 and all(0<=a<=F(10,27) for a in w)
        assert all(3*sum(z*p[h] for z,p in zip(w,pts))==-pts[i][h] for h in (0,1))
