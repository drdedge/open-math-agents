"""A rational affine-thickness symmetric wedge with one stable face."""
if not __debug__:
    raise RuntimeError("Enable assertions for exact replay.")
from fractions import Fraction as F
from itertools import pairwise
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from locus import search
top=[(-894,449),(-726,784),(-474,1016),(-169,1159),(178,1209),(557,1154),(956,961),(1336,583),(1590,0)]
B=1591;L=100
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
q=top+[(x,-y) for x,y in reversed(top[:-1])];edges=list(pairwise(q+[q[0]]))
assert len(q)==17 and all(det(sub(b,a),sub(q[(i+2)%17],b))<0 for i,(a,b) in enumerate(edges))
# Integrate x^k times the upper half-width over each horizontal-coordinate interval.
def moment(k):
    val=0
    for (a,u),(b,v) in pairwise(top):
        m=F(v-u,b-a);h=u-m*a
        val+=h*F(b**(k+1)-a**(k+1),k+1)+m*F(b**(k+2)-a**(k+2),k+2)
    return val
w=[moment(k) for k in range(3)];g=(B*w[1]-w[2])/(B*w[0]-w[1])
assert -894<g<0 and B>max(x for x,y in q)
stable=[]
for i,(a,b) in enumerate(edges):
    d=sub(b,a);t=F(dot(sub((g,0),a),d),dot(d,d))
    assert t not in (0,1)
    if 0<t<1:stable.append(i)
assert stable==[16] and search(q)
xf=(g+L*L*B)/(1+L*L)
assert xf>max(x for x,y in q)
print("Stable side indices",stable,"among",len(q),"sides and 2 caps; x-centroid",g,"cap foot x",xf)
