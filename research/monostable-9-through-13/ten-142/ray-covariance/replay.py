"""Verify the supported-ray projection bounds and the covariance-augmented mixed dual."""
from functools import reduce
from math import gcd
from pathlib import Path
import gzip,json,sys
assert __debug__
here=Path(__file__).resolve().parent
research=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else here.parents[1]
sys.path[:0]=[str(research/'ten-mixed-orders'),str(research/'ten-physical-roots/model'),str(research/'ten-142')]
from order_check import P,rows
from primitives import sym,unit,linear,forms,pairs
from rules import combine,paths
from verify import cert
from foot import D,coord
from cov import raw,certify
from mixed_cap import model as capped
def read(f):return json.loads(gzip.decompress(f.read_bytes()))
def verify_ratios(order,db):
    shape=rows(order)
    treepaths=paths(P)
    rays={(0,0,1),(0,order[0],-1)}
    rays.update((w,P[w-1],1) for w in range(1,10) if all(len(path)<len(treepaths[w]) or w in path for path in treepaths))
    rates={}
    for (w,k,sg,a,b),q,side,receipt in db:
        assert (w,k,sg) in rays and type(q)==int and q>0 and side in (-1,1)
        numerator=sym(unit[w],linear((a,unit[0]),(b,unit[4])))
        den=sym(unit[w],unit[k]);factor=reduce(gcd,numerator,0)
        primitive=tuple(t//factor for t in numerator)
        assert cert(shape+[combine((sg*q,den),(-32*sg*side,primitive))],receipt)
        rates[a,b]=max(rates.get((a,b),0),q*factor)
    depth=len(treepaths[order[0]])-1
    assert depth in (5,6)
    rates[1,0]=max(rates.get((1,0),0),75 if depth==5 else 65)
    return rates
def augmented(order,rates):
    n,E,R,groups,cones=capped(P,order[0],[0,4],order)
    assert n==55*D
    # The capped model indexes X, ten H, eighteen first moments, eighteen
    # square moments, and eight mixed moments, each with D Gram entries.
    base=forms(P,order[0]);root=[sym(unit[0],u) for u in unit]
    for j,k in enumerate(order):
        base.extend(combine((1,root[t]),(-1,root[k])) for t in range(10) if t not in order[:j+1])
    for h in range(10):
        source=[k for k in order if k!=h][:3]
        base.append(combine((-9,root[h]),*[(v,root[k])for v,k in zip((-10,-10,-7),source)]))
    frows=[{t:z*(1+(i!=j)) for t,(z,(i,j)) in enumerate(zip(f,pairs)) if z} for f in base]
    for (a,b),q in sorted(rates.items()):
        Z=[raw((-(9*1024*(a+b)**2+q*q),coord(t)),
               *[(36*1024*a*a,coord(i*D+t)) for i in range(29,38)],
               *[(36*1024*b*b,coord(i*D+t)) for i in range(38,47)],
               *[(72*1024*a*b,coord(i*D+t)) for i in range(47,55)]) for t in range(D)]
        cones.append((10,Z))
        R.extend(raw(*[(z,Z[t]) for t,z in f.items()]) for f in frows)
    return n,E,R,groups,cones
for f in sorted(here.glob('rays-tight-cap142-04-*.gz')):
    key=f.stem.split('-')[-1];order=tuple(map(int,key))
    db=read(here/f'variance-ratios-{key}.gz')
    rates=verify_ratios(order,db)
    assert certify(augmented(order,rates),read(f))
    print(key,len(db),'exact ratio certificates;',sorted(rates.items()),'in units of 1/32; mixed dual verified')
from itertools import permutations
old=set()
for f in (research/'ten-142/orders').glob('*.gz'):old.update(read(f))
for folder in ('physical','mixed'):
    old.update(f.stem.split('-')[-1] for f in (research/'ten-142'/folder).glob('*.gz'))
starts='8796 8973 8976 9873 9876'.split()
remaining=[s+''.join(p)+'0' for s in starts for p in permutations(sorted(set('123456789')-set(s))) if not any((s+''.join(p)+'0').startswith(k) for k in old)]
assert len(remaining)==35
closed={f.stem.split('-')[-1] for f in here.glob('rays-tight-cap142-04-*.gz')}
remaining=[o for o in remaining if not any(o.startswith(k) for k in closed)]
assert [sum(o.startswith(k) for o in remaining) for k in starts]==[0,0,12,0,11]
print('23 complete orders remain, 12 under 8976 and 11 under 9876.')
