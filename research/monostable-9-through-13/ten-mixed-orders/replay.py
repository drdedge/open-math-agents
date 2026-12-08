"""Exact mixed-moment exclusions on the previously surviving orders of tree 112."""
from pathlib import Path
import os,sys
here=Path(__file__).resolve().parent
baseline=here.parent/'ten-physical-roots'
conditions=here.parent/'ten-112-conditions'
sys.path[:0]=[str(here),str(baseline/'model'),str(conditions)]
os.chdir(conditions)
from models import model,trees,certify,get
from edge_prefix import model as first
from fifth112 import candidates
current=['7869','7896','8679','8697','8769','8796','8967','8976']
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
        assert certify(model(p,o[0],[0,3],o+(5,),"cap"),get(f))
        closed.append(key)
        print(f'112 {key} excluded through fifth-position cases {cs}, with 1 and 2 interchangeable')
assert closed==['7869','8679','8697','8769','8796','8967','8976']
print('remaining bottom-four orders on tree 112:',','.join(k for k in current if k not in closed))
print('whole-tree survivors: 49')
