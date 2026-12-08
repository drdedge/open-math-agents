from pathlib import Path
from fractions import Fraction
from itertools import combinations
import json,sys
R=Path(__file__).resolve().parent
sys.path.insert(0,str(R.parents[1]/'ten-affine-controls'))
from proof_core import geom,dot,det,verify
if not __debug__:raise RuntimeError('Assertions required')
src=json.loads((R.parent/'witness/planes.json').read_text())
cap=Fraction(src['cap_height']);side=src['ring_rows']
normals=[(0,0,cap.denominator)]+side+[(-x,-y,z) for x,y,z in side]
offsets=[cap.numerator]+[src['scale']]*14
rows=json.loads((R/'direct-controls.json').read_text())
assert len(rows)==105 and {tuple(d) for d,B,s in rows}==set(combinations(range(15),2))
from collections import Counter
baseline=Counter()
for drop,B,stable in rows:
    assert det(*B)
    ids=[i for i in range(15) if i not in drop]
    n,h,_=geom(ids,normals,offsets)
    v=[[dot(a,col)/b for col in zip(*B)] for a,b in zip(n,h)]
    gap=[max(dot(a,b)-dot(a,a) for j,b in enumerate(v) if j!=i) for i,a in enumerate(v)]
    z=[[a[0]/b,a[1]/(src['transverse_divisor']*b),a[2]/b] for a,b in zip(n,h)]
    g0=[max(dot(a,b)-dot(a,a) for j,b in enumerate(z) if j!=i) for i,a in enumerate(z)]
    assert all(g0)
    baseline[sum(x<0 for x in g0)]+=1
    assert all(gap) and [i for i,x in enumerate(gap) if x<0]==stable and len(stable)==2
print('105 bounded 13-face double deletions; 105 attaining invertible rational affine factors; exactly two strictly stable faces in every recorded image.')
print('Original metric (stable count: number of deletions):',sorted(baseline.items()))

import lzma
for drop in [(1,14),(6,9)]:
    ids=[i for i in range(15) if i not in drop]
    archive=R/f'proof-{drop[0]}-{drop[1]}.xz'
    obj=json.loads(lzma.decompress(archive.read_bytes()))
    assert obj['ids']==list(range(13))
    assert verify(obj,geom(ids,normals,offsets))==set(range(13))
    mate=tuple(sorted(i+7 if i<=7 else i-7 for i in drop))
    print(f'Deletions {drop} and {mate}: minimum two over nondegenerate affine images.')
