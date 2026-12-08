"""Replay rank-prefix results separately from the distinct Gram-module namespace."""
from pathlib import Path
import gzip,json,sys
from itertools import permutations
from collections import Counter
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root/'ten-ranked'))
from rank import rows,forms,verify
from lift import checklift
from geometry import geometry
def get(f):return json.loads(gzip.decompress(f.read_bytes()))
trees=json.loads((root/'ten-centroid/targets.json').read_bytes())
for ix in (112,142):
    p=tuple(trees[str(ix)]);base=forms(p,-1);fixed=base+geometry(p);probe=(1,)+(0,)*9
    def fs(key):
        order=tuple(map(int,key));assert len(order)==len(set(order)) and 1<=len(order)<=4
        return fixed+rows(p,[(probe,order)])[len(base):]
    geo=get(root/'ten-ranked'/f'georank-{ix}-1000000000.gz')
    for pre,dual in geo.items():assert verify(fs(pre),dual)
    seen=set(geo)
    for f in (root/'ten-ranked').glob(f'lift-{ix}-*.gz'):
        lift=get(f)
        for pre,dual in lift.items():
            assert dual['labels']==[0] and checklift(fs(pre),dual)
        seen.update(lift)
    live=[o for o in permutations(range(10),4)if all(''.join(map(str,o[:d]))not in seen for d in range(1,5))]
    counts=Counter(o[0]for o in live)
    assert counts==({6:10,7:18,8:24,9:18} if ix==112 else {8:3,9:2})
    print(f'{ix}: prior ranked leaves {len(live)} by first label {dict(sorted(counts.items()))}',flush=True)
    if ix==112:
        footprint=get(root/'model/path-0124-112.gz')
        live=[o for o in live if str(o[0])not in footprint]
        assert len(live)==42
        print('112: physical certificates cover 28 of 70 previously open ranked leaves; 42 remain',flush=True)
