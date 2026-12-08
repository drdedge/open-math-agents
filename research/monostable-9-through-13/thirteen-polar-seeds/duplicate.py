"""Clustered necessary true-cone-mass conditions on 13 projected polar normals."""
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations
from functools import cache
import json,sys
P=Path(__file__).resolve().parent
@cache
def geom(key):
    p,A=json.loads((P/'caps'/f'{key}.json').read_text());v=[(F(x,10**8),F(y,10**8)) for x,y,_ in A]
    W=[set() for _ in v]
    for a,b in combinations(v,2):
        d=a[0]*b[1]-a[1]*b[0]
        if not d:continue
        y=((b[1]-a[1])/d,(a[0]-b[0])/d);s=[1-x[0]*y[0]-x[1]*y[1] for x in v]
        if min(s)>=0:
            for k,t in enumerate(s):
                if not t:W[k].add(y)
    return v,[[[1-a[0]*x[0]-a[1]*x[1] for x in w] for a in v] for w in W]
def model(key,mult,sources):
    V,W=geom(key);r=[]
    def row(q,b=0):r.append((q,F(b)))
    def eq(q,b=0):row(q,b);row({k:-x for k,x in q.items()},-b)
    eq(dict.fromkeys(range(10),1),1)
    for z in range(2):eq({k:a[z] for k,a in enumerate(V)})
    for k,m in enumerate(mult):row({k:-1},-F(m,4))
    for i,h in enumerate(sources):
        off=10*i+10;eq({off+k:1 for k in range(10)},1)
        for z in range(2):eq({off+k:a[z] for k,a in enumerate(V)},-V[h][z]/3)
        for k,m in enumerate(mult):
            t=off+k;row({t:-1},-F(10*(m-(k==h)),27));row({t:-1,k:4})
            if W[k][h]:
                s=W[k][h];row({t:3,k:-max(s)});row({t:-3,k:8+min(s)})
    n=10+10*len(sources)
    for i in range(n):row({i:1})
    return n,r
def check(key,rep,src,w):
    assert len(set(rep))==len(rep) and all(0<=t<10 for t in rep) and len(rep)==3
    assert len(set(src))==len(src) and all(0<=t<10 for t in src)
    m=[1+(k in rep) for k in range(10)];n,r=model(key,m,src);a=[F(0)]*n;b=F(0)
    for i,z in w:
        assert type(i)==int and 0<=i<len(r) and type(z)==int and z>0
        q,t=r[i];b+=z*t
        for j,c in q.items():a[j]+=z*c
    assert b>sum(max(x,0) for x in a)
def search():
    import numpy as np
    from scipy.optimize import linprog
    for f in sorted((P/'caps').glob('[0-9]*.json')):
        key=f.stem;sources=list(range(10));out={}
        for dup in combinations(range(10),3):
            m=[1+(k in dup) for k in range(10)];n,rs=model(key,m,sources)
            A=np.zeros((len(rs),n+1));b=[]
            for j,(d,t) in enumerate(rs):
                for i,c in d.items():A[j,i]=-c
                A[j,-1]=-1;b.append(-t)
            sol=linprog([0]*n+[1],A_ub=A,b_ub=b,bounds=[(None,None)]*n+[(0,None)],method='highs');assert sol.success
            if sol.fun>1e-7:
                w=[(i,round(-z*10**10)) for i,z in enumerate(sol.ineqlin.marginals) if round(-z*10**10)>0];check(key,dup,sources,w);out[''.join(map(str,dup))]=w
        (P/'caps'/f'proof-{key}.json').write_text(json.dumps(out));print(key,len(out),'of 120',flush=True)
def replay():
    if not __debug__:raise RuntimeError('Use Python without -O.')
    for f in sorted((P/'caps').glob('proof-*.json')):
        key=f.stem.split('-')[1];data=json.loads(f.read_text())
        for dup,w in data.items():check(key,tuple(map(int,dup)),list(range(10)),w)
        print(key,'geometric multiplicity patterns excluded',len(data))
if __name__=='__main__':search() if 'search' in sys.argv else replay()
