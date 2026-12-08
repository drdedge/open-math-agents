"""Exact new mixed facet exclusions within the 61 previously open tree-142 orders."""
from itertools import permutations
from pathlib import Path
import sys
assert __debug__
here=Path(__file__).resolve().parent
research=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else here.parents[1]
sys.path[:0]=[str(research/'ten-mixed-orders'),str(research/'ten-physical-roots/model')]
from models import model,trees,get,certify
ordinary=research/'ten-142'
old=set()
for f in (ordinary/'orders').glob('*.gz'):
    old.update(get(f))
old.update(f.stem.split('-')[-1] for f in (ordinary/'physical').glob('*.gz'))
starts='8796 8973 8976 9873 9876'.split()
unresolved=[k+''.join(s)+'0' for k in starts for s in permutations(sorted(set('123456789')-set(k))) if not any((k+''.join(s)+'0').startswith(q) for q in old)]
assert len(unresolved)==61
covered=set()
for f in sorted(here.glob('mixed-*.gz')):
    _,tag,label,key=f.stem.split('-')
    assert tag in ('cap142','edge142') and any(o.startswith(key) for o in unresolved)
    o=tuple(map(int,key))
    assert certify(model(trees[142],o[0],list(map(int,label)),o,'cap' if tag=='cap142' else 'base'),get(f))
    covered.add(key)
    print(key,'verified',tag,'sources',label)
remain=[k for k in unresolved if not any(k.startswith(q)for q in covered)]
print([(s,sum(k.startswith(s)for k in remain))for s in starts])
print(len(remain),'of the previous 61 complete root orders remain.')
assert [sum(k.startswith(s) for k in remain) for s in starts] == [0,12,12,0,11]
assert all(set(k[:5])==set('36789') for k in remain)
print('The five lowest root projections have labels {3,6,7,8,9}.')
