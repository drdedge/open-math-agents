"""Exact full-dimensional monostable wedge with fifteen lateral faces."""
if not __debug__:
    raise RuntimeError("Enable assertions for exact replay.")
from fractions import Fraction as F
from pathlib import Path
from json import loads
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from locus import cycle,det,dot,search
q=[tuple(a) for a in loads((Path(__file__).resolve().parent/'spiral15.json').read_text())]
assert len(q)==15
q=list(reversed(q))  # counterclockwise order
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
assert all(det(sub(b,a),sub(q[(i+2)%15],b))>0 and det(a,b)>0 for i,(a,b) in enumerate(cycle(q)))
mx=my=xx=xy=yy=0
for (x,y),(u,v) in cycle(q):
    z=x*v-y*u
    mx+=z*(x+u);my+=z*(y+v)
    xx+=z*(x*x+u*u+(x+u)**2);yy+=z*(y*y+v*v+(y+v)**2)
    xy+=z*(x*y+u*v+(x+u)*(y+v))
d=xx*yy-xy*xy
c=(F(-4*(yy*mx-xy*my),d),F(-4*(xx*my-xy*mx),d))
assert 4*mx+xx*c[0]+xy*c[1]==4*my+xy*c[0]+yy*c[1]==0
smallest=min(1+dot(c,p) for p in q)
assert smallest>0
L=10**5
assert 1/(1+L*L*dot(c,c))<smallest
stable=[]
for i,(a,b) in enumerate(cycle(q)):
    edge=sub(b,a);t=F(-dot(a,edge),dot(edge,edge))
    assert t not in (0,1)
    if 0<t<1:stable.append(i)
assert len(stable)==1 and search(q)
print('17-facet wedge: one strictly stable side, two strictly unstable caps; root',stable[0])
