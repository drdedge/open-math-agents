from pathlib import Path
import json,gzip,sys,math
from fractions import Fraction as F
from box_lift import intervals,pairs,D
from optimized import tighten
from verify import covered,marked
from rules import paths
def cuts(p,j,S,limit=36):
    assert limit in (36,108)
    old=intervals(p,j);z=tighten(p,j,old,S);r=[]
    for t,(a,b) in enumerate(pairs):
        for s in (-1,1):
            u=z[a,b][1] if s==1 else -z[a,b][0]
            u=F(math.ceil(200*u),200)
            gain=1-u
            if a==0 or a==b:gain+=F(1,5)
            if u<1 and t>0:r.append((gain,t,s,u))
    rows=[]
    for _,t,s,u in sorted(r,reverse=True)[:limit]:
        row=[0]*D;row[0]=2*u.numerator;row[t]-=s*u.denominator*(2 if pairs[t][0]==pairs[t][1]else 1);rows.append(row)
    return rows
def get(f):return json.loads(gzip.decompress(f.read_bytes()))
if __name__=='__main__':
    from lifted_search import solve
    import numpy as np
    root=Path('.');db=json.loads(Path('targets.json').read_bytes())
    out=Path('lift-data');out.mkdir(exist_ok=True)
    import os
    limit=int(os.environ.get('GRAM_LIMIT','36'))
    labels=list(map(int,sys.argv[1])) if len(sys.argv)>1 else [0]
    files=[Path('ranges')/f'{i}.gz' for i in sys.argv[2:]] if len(sys.argv)>2 else sorted(Path('ranges').glob('*.gz'),key=lambda f:tuple(map(int,f.stem.split('-'))))
    for f in files:
        k,j=map(int,f.stem.split('-'));p=tuple(db[str(k)]);dest=out/f.name
        if dest.exists() or list(Path('../ten-centroid').glob(f'*-{k}--1-*.json.gz')):continue
        S=get(f);ms=[]
        for row in cuts(p,j,S,limit):
            m=np.zeros((10,10),dtype=int)
            for (a,b),v in zip(pairs,row):m[a,b]=m[b,a]=v
            ms.append(m)
        print(k,j,flush=True)
        v=solve(p,j,labels,True,ms)
        if isinstance(v,dict):
            v['parents']=p;v['limit']=limit
            dest.write_bytes(gzip.compress(json.dumps(v,separators=(',',':')).encode(),mtime=0))
