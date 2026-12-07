"""Exact conservative int64 screen for positive diagonal metrics."""
from itertools import product
from functools import cache
from affine_ball import matrixrows
from intervals import P,merge,poly,centralbox
import numpy as np
@cache
def table(ij,s,t):
    fixed=tuple(p for i,p in enumerate(P) if i not in ij)
    a,b=merge(ij,s),merge(ij,t)
    U=poly((*fixed,a));V=poly((*fixed,b));I=poly((*fixed,a,b))
    lo,hi,S=centralbox(U,V,I)
    corners=[(S,*xyz) for xyz in product(*zip(lo,hi))]
    rows=[];tags=[]
    def add(i,j,co):
        for c in corners:
            v=[sum(h*x for h,x in zip(c,r)) for r in co[:3]]
            den=max(map(abs,v)) or 1
            rows.append([x*(1<<23)//den for x in v]);tags.append(13*i+j)
    for i,p in enumerate(fixed):
        for j,q in enumerate(fixed):
            if i!=j:add(i,j,matrixrows(p,p,q))
        for u in (a,b):add(i,12,matrixrows(p,p,u))
    for j,q in enumerate(fixed):
        add(12,j,matrixrows(a,a,q));add(12,j,matrixrows(b,b,q))
        mixed=tuple(tuple(x+y for x,y in zip(r,z))for r,z in zip(matrixrows(a,b,q),matrixrows(b,a,q)))
        add(12,j,mixed)
    return np.array(rows,dtype=np.int64),np.array(tags,dtype=np.int16)
@cache
def fast_graph(ij,s,t,w):
    rows,tags=table(ij,s,t)
    assert sum(w)<(1<<38)
    bad=tags[rows@np.array(w,dtype=np.int64)<=0]
    g=np.zeros(169,dtype=bool);g[bad]=True;g=g.reshape(13,13)
    return tuple(frozenset(map(int,np.flatnonzero(v))) for v in g)
