"""Check the integer support planes and all rational vertices of a 14-face body."""
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations
import json,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent.parent/'ten-affine-controls'))
from proof_core import geom,dot,det,cross
if not __debug__:raise RuntimeError('Use Python with assertions enabled.')
data=json.loads((HERE/'planes.json').read_text())
N=data['normals'];d=data['denominator']
assert len(N)==14 and type(d) is int and d>0
V=set()
for i,j,k in combinations(range(14),3):
    a,b,c=N[i],N[j],N[k]
    v=det(a,b,c)
    if not v:continue
    x=tuple(F(d*sum(col),v) for col in zip(cross(b,c),cross(c,a),cross(a,b)))
    if all(dot(x,p)<=d for p in N):V.add(x)
if '--write-vertices' in sys.argv:
    (HERE/'vertices.json').write_text(json.dumps([[str(t) for t in x] for x in sorted(V)],indent=2)+'\n')
listed=[tuple(map(F,row)) for row in json.loads((HERE/'vertices.json').read_text())]
assert V==set(listed) and len(V)==len(listed)
ns,hs,adj=geom(range(14),N,[d]*14)
p=[tuple(F(x,h) for x in row) for row,h in zip(ns,hs)]
g=[max(dot(v,w)/dot(v,v)-1 for j,w in enumerate(p) if i!=j) for i,v in enumerate(p)]
assert all(g) and [i for i,z in enumerate(g) if z<0]==[0]
assert min(map(abs,g))>F(10973,10**7)
print(f'{len(V)} verified rational vertices, 14 exposed facets. Unique stable face 0.')
print('All absolute normalized blocker gaps exceed 0.0010973.')
