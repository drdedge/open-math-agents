"""A 16-facet limit wedge, with zero thickness on precisely one entire base edge."""
if not __debug__:
    raise RuntimeError("Enable assertions for exact replay.")
from fractions import Fraction as F
from json import loads
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from locus import setup,cycle,det,dot
q,K=setup(loads((HERE/'zero16.json').read_text()))
def diff(a,b):return tuple(x-y for x,y in zip(a,b))
for i,(a,b) in enumerate(cycle(q)):
    assert det(diff(b,a),diff(q[(i+2)%len(q)],b))>0
index=11
a,b=q[index:index+2];normal=b[1]-a[1],a[0]-b[0];h=det(a,b)
slack=lambda p:h-dot(p,normal)
assert [j for j,p in enumerate(q) if slack(p)==0]==[index,index+1]
assert all(slack(p)>=0 for p in q)
x,y,w=K[index];g=F(x,w),F(y,w)
stable=[]
for i,(a,b) in enumerate(cycle(q)):
    d=diff(b,a);t=F(dot(diff(g,a),d),dot(d,d))
    assert t not in (0,1)
    if i!=index and 0<t<1:stable.append(i)
L=100
foot=tuple(v+L*L*slack(g)*n/(1+L*L*dot(normal,normal)) for v,n in zip(g,normal))
assert any(det(diff(b,a),diff(foot,a))<0 for a,b in cycle(q))
assert len(q)==15 and stable==[14]
print('16-facet wedge: 14 positive-area side faces, exactly one stable; both cap feet strictly outside.')
