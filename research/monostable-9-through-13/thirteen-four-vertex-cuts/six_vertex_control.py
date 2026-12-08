"""An exact thirteen-face sample with a small second stability margin."""
import json
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE),str(HERE.parent/'ten-affine-controls')]
from replay import base,dot
from proof_core import geom

def main():
    if not __debug__:raise RuntimeError('Enable assertions.')
    record=json.loads((HERE/'six-vertex-control.json').read_text())
    ns=[n for i,n in enumerate(base.N) if i not in record['deleted']]
    hs=[dot(a,a) for a in ns]
    points,_,_=base.geom(ns,hs)
    n,h=record['plane'][:3],record['plane'][3]
    signs=[dot(n,p)-h for p in points]
    assert 0 not in signs and [i for i,s in enumerate(signs) if s>0]==record['removed']
    kept=[p for p,s in zip(points,signs) if s<0]
    origin=tuple(sum(row)/len(kept) for row in zip(*kept))
    ns=[*ns,n]
    hs=[q-dot(a,origin) for a,q in zip(ns,[*hs,h])]
    assert min(hs)>0
    integral=[tuple(x*b.denominator for x in a) for a,b in zip(ns,hs)]
    ns,hs,_=geom(range(13),integral,[b.numerator for b in hs])
    margin=[max(hs[i]*dot(a,b)/(hs[j]*dot(a,a))-1 for j,b in enumerate(ns) if j!=i) for i,a in enumerate(ns)]
    stable=sorted((x,i) for i,x in enumerate(margin) if x<0)
    assert len(stable)==record['stable']==2 and 0 not in margin
    gap=-stable[1][0]
    assert 16 < gap*10**9 < 17
    print('Stable facets, interior labels:',[i for _,i in stable])
    print('Positive second stability margin lies strictly between 16 and 17 parts per billion.')

if __name__=='__main__':main()
