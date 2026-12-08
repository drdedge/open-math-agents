"""Replay endpoint certificates on a continuous interval of mixed wall totals."""
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path
from math import lcm
import sys, gzip, json
assert __debug__
here = Path(__file__).resolve().parent
root = Path(sys.argv[1]).resolve() if len(sys.argv)>1 else here.parents[1]
sys.path[:0] = [str(root/'ten-142'), str(root/'ten-physical-roots/model')]
from order_check import rows
from primitives import sym
from verify import cert

def endpoint(t):
    c = 31*t/100 + F(31,150)
    assert 2*c < t < 3*c
    vertices = set()
    for i,j,k in permutations((1,2,3,5,6,7,8,9),3):
        v = [F(0)]*10
        v[i] = v[j] = c
        v[k] = t-2*c
        vertices.add(tuple(v))
    assert len(vertices)==168
    return sorted(vertices)

for prefix in ('89763','98763'):
    shape = rows(tuple(map(int,prefix)))
    data = json.loads(gzip.decompress((here/f'interval-{prefix}.gz').read_bytes()))
    assert set(data) == {"33/20"}
    for hi,(w,duals) in data.items():
        assert len(w) == 10 and all(type(x) is int for x in w)
        points = endpoint(F(8,5))+endpoint(F(hi))
        assert len(points)==len(duals)
        for point,dual in zip(points,duals):
            v = [-3*z-int(i in (0,4)) for i,z in enumerate(point)]
            den = lcm(*(z.denominator for z in v))
            row = sym(dict(enumerate(w)),dict(enumerate(int(z*den) for z in v)))
            assert cert(shape+[tuple(-a for a in row)],dual)
        print(prefix, 'excluded closed interval', F(8,5), F(hi), 'with',len(duals),'integer certificates',flush=True)
