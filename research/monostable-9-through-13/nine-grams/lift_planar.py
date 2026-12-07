from itertools import combinations
import numpy as np
from scipy.optimize import linprog
from scipy.spatial import ConvexHull
from pathlib import Path
import json
rng=np.random.default_rng(42069)
def lift(points):
    P=np.array(points,dtype=float)
    P/=np.linalg.norm(P[0])
    B=np.vstack([P.T,np.ones(9)])
    maps=[[]for t in range(9)]
    exterior=[[]for t in range(9)]
    for tri in combinations(range(9),3):
        T=B[:,tri]
        if abs(np.linalg.det(T))<1e-10:continue
        for i in range(9):
            z=np.linalg.solve(T,np.r_[-P[i]/3,1])
            if min(z)>-1e-11:
                w=np.zeros(9);w[list(tri)]=z;w[i]+=1/3
                maps[i].append(w)
            if i in tri:continue
            z=np.linalg.solve(T,np.r_[P[i],1])
            if min(z)>-1e-11:
                w=np.zeros(9);w[list(tri)]=z;w[i]-=1
                exterior[i].append(w)
    maps=list(map(np.array,maps))
    for rep in range(1000):
        h=rng.normal(0,1,9)
        for _ in range(4):
            rows=[]
            for m in maps:
                vals=m@h;rows.extend([m[np.argmax(vals)],-m[np.argmin(vals)]])
            for z in exterior:
                if len(z):
                    z=np.array(z);vals=z@h
                    rows.extend(z if min(vals)>-max(vals)else -z)
            rows=np.array(rows)
            res=linprog(np.r_[np.zeros(9),-1.],A_ub=np.c_[-rows,np.ones(len(rows))],b_ub=np.zeros(len(rows)),bounds=[(-1,1)]*9+[(None,None)],method='highs')
            if not res.success:break
            h=res.x[:9]
            if res.x[-1]>1e-7:
                # The grid preserves the planar scale and makes physical height tiny.
                Z=np.rint(1e12*h).astype(np.int64)
                return [[int(x)*10**10,int(y)*10**10,int(z)]for (x,y),z in zip(points,Z)]
            h+=rng.normal(0,.05,9)
if __name__=='__main__':
    out=[]
    for d in json.loads(Path('witnesses.json').read_text()):
        z=lift(d['points'])
        print(d['parents'],bool(z),flush=True)
        if z:out.append(dict(parents=d['parents'],points=z))
    Path('full_dimensional.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
