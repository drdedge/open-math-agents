"""Recompute every remaining depth-18 cut family from the depth-12 ledger."""
from itertools import groupby
from pathlib import Path
import sys,json
if not __debug__:raise RuntimeError('Run with assertions enabled.')
D=Path(__file__).resolve().parent
prior=D.parent/'thirteen-four-edge-fractions'
sys.path.insert(0,str(prior))
from interval_bounds import sandwich,dot,moments,verify

def main():
    pending=[r[:3] for r in json.loads((prior/'depth12.json').read_text()) if r[3]==0]
    assert len(pending)==1091
    certificates=[]
    for ij,rows in groupby(pending,key=lambda r:r[:2]):
        ns=[n for i,n in enumerate(sandwich.base.N) if i not in ij]
        bs=[dot(n,n) for n in ns]
        pts,W,M=sandwich.base.geom(ns,bs)
        faces=list(pts.values())
        adj={i:[j for j in range(20) if i!=j and len(faces[i]&faces[j])==2] for i in range(20)}
        data=moments(ns,bs,pts,W,M,32)
        for i,j,mask in rows:
            group=tuple(k for k in range(20) if mask&(1<<k))
            ok,n=verify(ns,faces,adj,group,data,18,coplanar=True,maxnodes=1000)
            certificates.append([i,j,mask,int(ok),n])
    assert certificates==json.loads((D/'depth18.json').read_text())
    passed=sum(row[3] for row in certificates)
    print(json.dumps(dict(tested=len(pending),additional_certified=passed,combined_certified=6198+passed,open=1091-passed)))
if __name__=='__main__':main()
