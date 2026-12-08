"""Exact central-section half-area tests and unrestricted-height exclusion radii."""
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations_with_replacement
import sys,json
HERE=Path(__file__).resolve().parent
RESEARCH=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else HERE.parent
sys.path[:0]=[str(RESEARCH/'ten-projection-thickness'),str(RESEARCH/'ten-gram-supports')]
from probe import polygon,area,split,tria
from verify_space import check as check3
from verify_planar import check as check2
def av(poly):return sum(area(t) for t in tria(poly))
def fraction(P,w):return av(split(P,w))/av(P)
def robust(P,q):
    R=max(sum(map(abs,v)) for v in P);d=F(1,2)
    while d*R>=1 or (1+d*R)**2*q>=F(1,4)*(1-d*R)**2:d/=2
    return d
def excluded(points):
    scale=max(abs(x)for p in points for x in p)
    P=polygon([tuple(F(x,scale)for x in a)for a in points])
    q=fraction(P,(4,1))
    return q,robust(P,q)if q<F(1,4) else None
def minimum(points):
    P=polygon(points);a=av(P)
    ws={(v[0]+w[0],v[1]+w[1]) for v,w in combinations_with_replacement(points,2)}
    ws.update((y,-x) for x,y in P);ws.update([(-x,-y)for x,y in ws]);ws.discard((0,0))
    return min(av(split(P,w))/a for w in ws)
def root_order(A):
    projection = [sum(x*y for x,y in zip(A[0],normal)) for normal in A]
    order = sorted(range(10),key=projection.__getitem__)
    assert all(projection[i] < projection[j] for i,j in zip(order[:4],order[1:5]))
    return order[:4]
if __name__=='__main__':
    assert __debug__
    controls=RESEARCH/'ten-all-source'/'planar-data';tc=json.loads((RESEARCH/'ten-all-source'/'targets.json').read_bytes())
    old=[];miss=[];radii=[]
    for f in sorted(controls.glob('*.json')):
        p,A=json.loads(f.read_bytes());assert p==tc[f.stem];check2(p,A)
        q,d=excluded(A)
        if d is None:miss.append(int(f.stem));assert minimum(A)>=F(1,4);continue
        old.append(int(f.stem));radii.append(d);print(f.stem,'(4,1) area fraction',float(q),'normalized radius',d)
    assert len(old)==40 and miss==[431,432]
    print('Historical central sections excluded:',len(old),'; exceptions',miss)
    files=sorted((HERE/'inputs').glob('*.json'));assert len(files)==5
    for f in files:
        p,A=json.loads(f.read_bytes());assert p==tc['142'];check3(p,A)
        assert root_order(A)==list(map(int,f.stem))
        xy=[a[:2] for a in A];check2(p,xy)
        q,d=excluded(xy);assert d is not None;radii.append(d)
        print('142',f.stem,'exposed 3D control; (4,1) area fraction',float(q),'normalized radius',d)
    print('Minimum dyadic exclusion radius across all 45 configurations:',min(radii))
    files=sorted((HERE/'widearea').glob('*.json'));assert len(files)==4
    for f in files:
        p,A=json.loads(f.read_bytes());assert p==tc['142'];check2(p,A);assert root_order(A)==list(map(int,f.stem))
        q=minimum(A);assert q>F(1,4);print('Alternate 142',f.stem,'least half-area fraction',float(q))
