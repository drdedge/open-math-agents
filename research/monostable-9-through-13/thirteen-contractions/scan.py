from itertools import combinations
from fractions import Fraction as F
import json
from pathlib import Path
import numpy as np
from metric_opt import volume
from exact import N,dot,cross
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def faces(v):
    faces=set()
    for i,j,k in combinations(range(len(v)),3):
        n=cross(sub(v[j],v[i]),sub(v[k],v[i])); z=[dot(n,sub(p,v[i])) for p in v]
        if not any(z):continue
        if min(z)>=0 or max(z)<=0:faces.add(tuple(i for i,s in enumerate(z) if not s))
    return sorted(faces)
Aq=[tuple(F(300*k,dot(n,n)) for k in n) for n in N]
A=np.array(Aq,float);facets=faces(Aq)
edges=[ij for ij in combinations(range(14),2) if sum(set(ij)<=set(f) for f in facets)==2]
def chart(ij,t,off=0):
    i,j=ij
    return np.vstack([np.delete(A,ij,axis=0),(1-t)*A[i]+t*A[j]+off])
def score(ij,t,H=None,off=0):
    a=chart(ij,t,off)
    val=volume(a)
    if not val:return None
    g,_,w=val
    p=a/(1-a@g)[:,None]
    G=p@p.T if H is None else p@H@p.T
    R=G/G.diagonal()[:,None]-1
    np.fill_diagonal(R,-np.inf)
    gaps=R.max(1)
    return sorted(gaps)[1],gaps,p
if __name__=='__main__':
    print('facets/edges',len(facets),len(edges),flush=True)
    rows=[]
    for ij in edges:
        for t in np.linspace(0,1,101):
            v=score(ij,t)
            if v:rows.append([*ij,float(t),float(v[0]),int(sum(v[1]<0))])
    print('valid',len(rows),'counts',np.unique([r[-1] for r in rows],return_counts=True))
    print(sorted(rows,key=lambda x:-x[3])[:10])
    Path('scan.json').write_text(json.dumps(rows,separators=(',',':')))
