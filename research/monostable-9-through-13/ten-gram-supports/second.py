"""Branch on the second axial projection with independent capped source representations."""
import json,gzip,sys
from pathlib import Path
from functools import cache
from fractions import Fraction as F
from rules import paths,shape_rows,combine,envelope
from primitives import sym,unit
from verify import cert,marked,covered
N=10
@cache
def rows(p,j,k):
    A=[sym(unit[0],x)for x in unit];fs=list(shape_rows(p,j))
    for h in range(N):
        if h not in(j,k):fs.append(combine((1,A[h]),(-1,A[k])))
        if h==j:fs.append(combine((-1,A[h]),(-3,A[k])))
        else:fs.append(combine((-9,A[h]),(-10,A[j]),(-17,A[k])))
    # A third projection cannot go below its unconditional depth-dependent floor.
    t=paths(p)
    L=[F(1)]+[envelope(len(q)-1,len(t[j])-len(q)+1 if a in t[j] else 0)[0,1][0] for a,q in enumerate(t[1:],1)]
    for h in range(N):
        others=sorted(L[i] for i in range(N)if i not in(h,j,k))
        ranked=[i for i in (j,k) if i!=h];weights=(10,10,7)
        rest=sum(w*l for w,l in zip(weights[len(ranked):],others))
        fs.append(combine((-9,A[h]),*[( -w,A[i])for w,i in zip(weights,ranked)],(-rest,A[0])))
    return fs
def main():
    from search import solve
    db=json.loads(Path('targets.json').read_bytes());out=Path('second-data');out.mkdir(exist_ok=True)
    for ki,parents in db.items():
        if int(ki)in (109,142) or list(Path('../ten-centroid').glob(f'*-{ki}--1-*.json.gz')):continue
        p=tuple(parents);dest=out/f'{ki}.gz'
        rec=json.loads(gzip.decompress(dest.read_bytes())) if dest.exists()else {}
        seen=set()
        for j,q in enumerate(paths(p)):
            if len(q)<=4 or marked(p,j)in seen:continue
            seen.add(marked(p,j))
            rr=rec.setdefault(str(j),{})
            for k in range(N):
                if k==j or str(k)in rr:continue
                f=rows(p,j,k);du,_=solve(f)
                if du:rr[str(k)]=du
            rows.cache_clear()
        dest.write_bytes(gzip.compress(json.dumps(rec,separators=(',',':')).encode(),mtime=0))
        print(ki,[int(j) for j,cs in rec.items()if len(cs)==N-1],sum(map(len,rec.values())),flush=True)
if __name__=='__main__':main()
