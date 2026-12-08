from fractions import Fraction as F
from pathlib import Path
from itertools import combinations
from functools import cmp_to_key
import math,json,sys
R=Path(__file__).resolve().parent
src=R.parent/'ten-all-source/planar-data'
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def polygon(raw):
    V=set()
    for a,b in combinations(raw,2):
        den=det(a,b)
        if not den:continue
        y=(F(b[1]-a[1],den),F(a[0]-b[0],den))
        if all(dot(c,y)<=1 for c in raw):V.add(y)
    def compare(x,y):
        half=lambda a:int(a[1]<0 or (a[1]==0 and a[0]<0))
        if half(x)!=half(y):return half(x)-half(y)
        z=det(x,y)
        return (z<0)-(z>0)
    return sorted(V,key=cmp_to_key(compare))
def split(poly,w,sgn=1):
    out=[]
    for i,a in enumerate(poly):
        b=poly[(i+1)%len(poly)]
        ga=sgn*dot(a,w);gb=sgn*dot(b,w)
        if ga>=0:out.append(a)
        if ga*gb<0:out.append(tuple((ga*y-gb*x)/(ga-gb) for x,y in zip(a,b)))
    return out
def tria(poly):
    for a,b in zip(poly[1:],poly[2:]):yield (poly[0],a,b)
def area(T):return abs(det(sub(T[1],T[0]),sub(T[2],T[0])))/2
def weights(T,g):
    # integrals of each barycentric coordinate times the affine g
    z=[g(y) for y in T]
    return [area(T)*(sum(z)+v)/12 for v in z]
def moments(P,w):
    g=lambda y:dot(w,y)
    N=split(P,w,-1)
    W=0; m=[0,0]
    for T in tria(N):
        ws=weights(T,lambda y:-g(y));W+=sum(ws)
        for k in range(2):m[k]+=sum(a*v[k] for a,v in zip(ws,T))
    u=tuple(q/W for q in m)
    pos=0
    for i,a in enumerate(P):
        b=P[(i+1)%len(P)]
        d=det(sub(a,u),sub(b,u))
        assert d>0
        def tent(y):return det(sub(a,y),sub(b,y))/d
        for T in tria(split([u,a,b],w)):
            pos+=dot(weights(T,g),[tent(y) for y in T])
    return pos,W,u
def ratio(P,w):
    pos,W,u=moments(P,w)
    return pos/W
def run():
    out={}
    for p in sorted(src.glob('*.json')):
        pts=json.loads(p.read_text())[1];P=polygon(pts)
        # Float for direction selection, exact rational evaluation for saved outcomes.
        v=[tuple(map(float,q)) for q in P]
        ws=[(a,b) for a in range(-9,10) for b in range(-9,10) if math.gcd(a,b)==1]
        w=max(ws,key=lambda w:ratio(v,w))
        z=ratio(P,w);out[p.stem]=[w,str(z)]
        print(p.stem,len(P),w,round(float(z),5),flush=True)
    (R/'ratios.json').write_text(json.dumps(out))
if __name__=='__main__':run()
