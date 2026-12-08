from regions import *
from math import gcd,lcm
from functools import reduce
def hp(x,y):
    d=lcm(x.denominator,y.denominator);return (int(d*x),int(d*y),d)
def clean(v):
    g=reduce(gcd,v,0) or 1
    return tuple(k//g for k in v)
def line(v):
    w=clean(v);return w if next((a for a in w if a),0)>0 else tuple(-k for k in w)
def area(poly):
    return len(poly)>=3 and any(det(poly[0],poly[1],p) for p in poly[2:])
def crop(poly,row):
    z=[dot(row,p) for p in poly]
    if min(z)>=0:return poly
    if max(z)<=0:return []
    out=[]
    for i,b in enumerate(poly):
        a=poly[i-1];va,vb=z[i-1],z[i]
        if va*vb<0:
            w=clean(tuple(va*y-vb*x for x,y in zip(a,b)));out.append(w if w[2]>0 else tuple(-x for x in w))
        if vb>=0:out.append(b)
    return out
def data(drop,u,v):
    n=RES[:drop]+RES[drop+1:];b=[dot(x,x) for x in n];rr=[]
    for I in combinations(range(len(n)),3):
        aa,bb,cc=[n[i] for i in I];d=det(aa,bb,cc)
        if not d:continue
        co=(cross(bb,cc),cross(cc,aa),cross(aa,bb))
        C=[[0]*3 for _ in range(3)]
        for i,c in zip(I,co):
            h=0 if i==u else 1 if i==v else 2
            for k in range(3):C[h][k]+=b[i]*c[k]
        if d<0:d=-d;C=[[-x for x in z] for z in C]
        rows=[]
        for i,m in enumerate(n):
            z=[-dot(m,s) for s in C];z[0 if i==u else 1 if i==v else 2]+=b[i]*d;rows.append(clean(z))
        rr.append((I,d,tuple(map(tuple,C)),rows))
    return n,b,rr
def nominal(poly):
    # Positive homogeneous sum is an interior point in Euclidean space.
    return tuple(map(sum,zip(*poly)))
def cells(drop,u,v):
    n,b,triples=data(drop,u,v)
    for sg,sh,h in allowed(drop,u,v):
        poly=[hp(sg*x/(1-x-y),sh*y/(1-x-y)) for x,y in h]
        if not area(poly):continue
        regions=[];kept=[]
        for I,d,C,rows in triples:
            D=poly
            for r in rows:
                D=crop(D,r)
                if not D:break
            if not D:continue
            assert area(D);kept.append((I,d,C,rows))
            edges=[]
            for i,p in enumerate(D):
                if p==D[i-1]:continue
                l=clean(cross(D[i-1],p));w=nominal(D)
                edges.append(l if dot(l,w)>0 else tuple(-x for x in l))
            regions.append(edges)
        parts=[poly]
        for edges in regions:
            outs=[]
            for p in parts:
                q=p;outside=[]
                for l in edges:
                    z=[dot(l,k) for k in q]
                    if max(z)<=0:q=[];break
                    if min(z)<0:
                        outside.append(crop(q,tuple(-x for x in l)));q=crop(q,l)
                if q:outs.extend(outside+[q])
                else:outs.append(p)
            parts=outs
        for p in parts:
            w=nominal(p);selected=[(I,d,C) for I,d,C,R in kept if all(dot(q,w)>=0 for q in R)]
            yield p,selected
if __name__=='__main__':
    import sys
    d,u,v=map(int,sys.argv[1:]);D=list(cells(d,u,v));print(len(D),sum(len(p)-2 for p,s in D));print([len(s) for p,s in D][:10])
