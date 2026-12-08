"""Replay the saved decimal points as rational polygon coordinates."""
import json
from fractions import Fraction as F
from pathlib import Path


def cross(p, q):
    return p[0]*q[1]-p[1]*q[0]


def dot(p, q):
    return sum(a*b for a, b in zip(p, q))


def succ(seq):
    return seq[1:]+seq[:1]


def replay(path):
    data=json.loads(path.read_text(), parse_float=F)
    x=data['x']
    p=list(zip(x[:24:2], x[1:24:2]))
    corners=[]
    for a,b in zip(p,succ(p)):
        d=cross(a,b)
        assert d<0
        v=((b[1]-a[1])/d,(a[0]-b[0])/d)
        assert all(dot(v,n)<1 for n in p if n not in (a,b))
        corners.append(v)
    edges=list(zip(corners,succ(corners)))
    area=sum(cross(v,w) for v,w in edges)
    g=[sum(cross(v,w)*(v[j]+w[j]) for v,w in edges)/(3*area) for j in (0,1)]
    h=F(1,1000)
    normals=[]
    for a in p:
        scale=1-dot(g,a)
        assert scale>0
        normals.append((a[0]/scale+x[24],a[1]/scale+x[25],h))
    normals.append((-3*x[24],-3*x[25],-3*h))
    slacks=[max(dot(a,b)-dot(a,a) for b in normals if b!=a) for a in normals]
    assert all(slacks)
    print(path.name, 'stable facets', [i for i,v in enumerate(slacks) if v<0],
          'second smallest slack',float(sorted(slacks)[1]))


if __name__=='__main__':
    for name in ['best.json','tree-best.json']:
        replay(Path(__file__).with_name(name))
