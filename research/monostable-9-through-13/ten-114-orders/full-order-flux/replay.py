"""Rebuild the 210-case baseline and check all additional physical exclusions."""
from itertools import permutations
from pathlib import Path
import gzip
import json
import sys

if not __debug__:
    raise RuntimeError('Run with assertions enabled.')
here = Path(__file__).resolve().parent
if len(sys.argv)>1:
    top = Path(sys.argv[1]).resolve()
else:
    top = here.parents[1]
    if not (top/'ten-114-orders').is_dir():
        top = top/'monostable-checkpoint/research/monostable-9-through-13'
sys.path[:0] = [str(top/'ten-114-orders'), str(top/'ten-mixed-orders'), str(top/'ten-physical-roots/model'), str(top/'ten-112-conditions')]
from models import trees, get, certify
from edge_prefix import model

data = json.loads((here/'manifest.json').read_text())
keys = '7698 7865 7869 7896 7968 7986 8765 8769 8796 8967 8976'.split()
assert set(data['remaining'])==set(keys)
p = trees[114]
assert p==(0,0,0,3,4,5,6,7,8)
baseline = {}
for key in keys:
    old = get(top/'ten-114-orders/proofs'/f'fullnext-114-{key}.gz')
    orders = [key+''.join(tail)+'0' for tail in permutations(sorted(set('123456789')-set(key))) if tail.index('1')<tail.index('2')]
    baseline[key] = {x for x in orders if not any(x.startswith(s) for s in old)}
assert sum(map(len,baseline.values()))==210
new = data['certificates']
assert set(new)==set('76981 78651 78654 786912 79681 798612 8765 876912 8967 897612'.split())
assert set(f.name for f in here.glob('*.gz'))=={f'first-{v}-{k}.gz' for k,v in new.items()}
for key,labels in sorted(new.items()):
    assert len(set(key))==len(key) and len(key)>=4 and all(i in '0123456789' for i in key)
    assert labels in ('0','03','013')
    assert any(x.startswith(key) for x in baseline[key[:4]])
    o = tuple(map(int,key))
    instance = model(p,o[0],list(map(int,labels)),o)
    assert certify(instance,get(here/f'first-{labels}-{key}.gz'))
    print(f'{key} verified with sources {labels}',flush=True)
for key,initial in sorted(baseline.items()):
    actual = sorted(x for x in initial if not any(x.startswith(s) for s in new))
    assert actual==data['remaining'][key]
    print(key,len(initial),'to',len(actual))
count = sum(map(len,data['remaining'].values()))
assert count==150 and sum(bool(v) for v in data['remaining'].values())==9
print('Tree 114:',210-count,'newly excluded canonical full orders;',count,'remain.')
