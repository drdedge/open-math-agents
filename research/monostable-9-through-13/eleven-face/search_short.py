import json
import sys
from functools import cache
from pathlib import Path
from itertools import product
import numpy as np
from solver import solve
from shortest import constraints

def matrix(u,v):
    return np.outer(u,v)+np.outer(v,u)

def rows(d,l,k,i,w):
    par=list(range(d))+([l]+list(range(d+1,d+k)) if k else [])
    n=1+len(par)
    e=np.eye(n,dtype=int)
    j=d+k if k else l
    c=np.array(w)@e[:d+1]
    return [matrix(e[t],e[p]-e[t]) for t,p in enumerate(par,1)]+[matrix(e[t],e[a]-e[b]) for t,a,b in constraints(par)]+[matrix(-e[0],e[0]+3*e[d]),matrix(-c,e[i]+3*e[j])]

def cert(args):
    a=rows(*args)
    ws,_=solve(a,np.ones(len(a)))
    if ws is None: return
    for s in [10000,10000000]:
        v=np.rint(ws*s).astype(int)
        if np.linalg.eigvalsh(-sum(x*b for x,b in zip(v,a)))[0]>0.01:return list(map(int,v))

def shapes(n):
    if n==1:return [()]
    return [p for parts in forest(n-1,1) for p in [tuple(parts)]]
@cache
def forest(n,m):
    if not n:return [()]
    return [(t,*f) for j in range(m,n+1) for t in shapes(j) for f in forest(n-j,j) if not f or j!=size(f[0]) or t<=f[0]]
@cache
def size(t):return 1+sum(map(size,t))
def paths(t,p=()):
    yield p
    for i,k in enumerate(t):yield from paths(k,p+(i,))
def signature(p,q):
    l=next((i for i,(a,b) in enumerate(zip(p,q)) if a!=b),min(len(p),len(q)))
    return l,len(q)-l

if __name__=='__main__':
    out=Path('short_weights.json')
    db=json.loads(out.read_text()) if out.exists() else {}
    for d in range(4,11):
        vecs=np.eye(d+1,dtype=int)
        tests=[(i,v) for i,v in enumerate(vecs)]+[(0,vecs[0]+s*vecs[j]) for s in (1,2,-1,-2) for j in range(1,d+1)]+[(i,vecs[0]+vecs[i]) for i in range(1,d+1)]
        for i,w in tests:
            key=str([d,i,list(map(int,w))])
            if key in db:continue
            kept={}
            for l in range(d+1):
                for k in range(11-d):
                    wt=cert((d,l,k,i,w))
                    if wt:kept[f'{l},{k}']=wt
            db[key]=kept
            out.write_text(json.dumps(db,separators=(',',':')))
        print(d,flush=True)
