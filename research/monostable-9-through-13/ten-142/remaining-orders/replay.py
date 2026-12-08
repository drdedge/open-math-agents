"""Verify new capped moment exclusions following the 23-order covariance stage."""
from pathlib import Path
from itertools import permutations
import sys
assert __debug__
here=Path(__file__).resolve().parent
tree=here.parent
research=tree.parent
sys.path[:0]=[str(research/'ten-mixed-orders'),str(research/'ten-physical-roots/model')]
from models import model,trees,get,certify
old=set()
for f in (tree/'orders').glob('*.gz'):old.update(get(f))
for folder,pattern in [('physical','*.gz'),('mixed','*.gz'),('ray-covariance','rays-tight-cap142-*.gz')]:
    old.update(f.stem.split('-')[-1] for f in (tree/folder).glob(pattern))
roots='8796 8973 8976 9873 9876'.split()
live=[k+''.join(x)+'0'for k in roots for x in permutations(sorted(set('123456789')-set(k)))if not any((k+''.join(x)+'0').startswith(v)for v in old)]
assert len(live)==23
done=set()
for f in sorted(here.glob('mixed-cap142-*.gz')):
    _,_,sources,key=f.stem.split('-');o=tuple(map(int,key))
    assert any(k.startswith(key) for k in live)
    assert certify(model(trees[142],o[0],list(map(int,sources)),o,'cap'),get(f))
    print(key,'verified with sources',sources)
    done.add(key)
remaining=[k for k in live if not any(k.startswith(v) for v in done)]
print([(s,sum(k.startswith(s)for k in remaining))for s in roots])
print(len(remaining),'complete tree-142 orders remain.')
