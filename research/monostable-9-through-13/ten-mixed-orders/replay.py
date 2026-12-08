"""Exact mixed-moment exclusions on the previously surviving orders of tree 112."""
from pathlib import Path
import json,os,sys
from itertools import permutations
if not __debug__:
    raise RuntimeError("Run the exact checker with assertions enabled.")
here=Path(__file__).resolve().parent
baseline=here.parent/'ten-physical-roots'
conditions=here.parent/'ten-112-conditions'
sys.path[:0]=[str(here),str(baseline/'model'),str(conditions)]
os.chdir(conditions)
from models import model,trees,certify,get
from edge_prefix import model as first
from fifth112 import candidates
current=['7869','7896','8679','8697','8769','8796','8967','8976']
# Independently reconstruct the previous eight from its ranked and edge
# prefix receipts. The full sweep replays the rational certificates in both.
geometric=get(baseline/'ten-ranked'/'georank-112-1000000000.gz')
edge=json.loads((baseline/'prefixes.json').read_text())
def covered(key,receipt):
    return any(key[:i] in receipt for i in range(1,len(key)+1))
old=[''.join(map(str,o)) for o in permutations(range(10),4) if o[0] in (7,8)]
pre_edge=[key for key in old if not covered(key,geometric)]
assert len(pre_edge)==42
assert [key for key in pre_edge if not covered(key,edge)]==current
p=trees[112];closed=[]
for key in current:
    o=tuple(map(int,key))
    g=here/f'mixed-apex112-03-{key}.gz'
    if g.exists():
        assert certify(model(p,o[0],[0,3],o,'apex'),get(g))
        closed.append(key)
        print(f'112 {key} excluded by mixed facet and volume ray covariance')
        continue
    f=here/f'mixed-edge112-03-{key}.gz'
    if f.exists():
        assert certify(model(p,o[0],[0,3],o),get(f))
        closed.append(key)
        print(f'112 {key} excluded by mixed second moments for sources 0 and 3')
        continue
    f=here/f'mixed-cap112-03-{key}5.gz'
    mode='cap';ls=[0,3]
    if key=='7896':
        f=here/f'mixed-augmented112-0135-{key}5.gz'
        mode='augmented';ls=[0,1,3,5]
    if f.exists():
        cs=candidates(p,o)
        assert 1 in cs and 2 not in cs and 5 in cs
        # The fifth-candidate generator removes the equivalent leaf 2.
        # Labels 1,2 are unmarked in o and interchangeable on this tree.
        for v in cs:
            if v==5:continue
            z=here/f'fifth112-03-{key}{v}.gz'
            if not z.exists():z=conditions/z.name
            assert certify(first(p,o[0],[0,3],o+(v,)),get(z))
        assert certify(model(p,o[0],ls,o+(5,),mode),get(f))
        closed.append(key)
        print(f'112 {key} excluded through fifth-position cases {cs}, with 1 and 2 interchangeable')
assert closed==current
previous=[tuple(row) for row in json.loads((baseline/'remaining-ten.json').read_text())]
assert len(set(previous))==len(previous)==49 and p in previous
print('all eight previously surviving bottom-four orders on tree 112 excluded')
print('new whole-tree exclusion:',list(p))
print('whole-tree survivors:',len(previous)-1)
