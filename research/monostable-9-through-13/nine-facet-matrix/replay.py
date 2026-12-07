"""Check the facet first-moment identity S²+S=4H1ᵀ in exact arithmetic."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import gzip,json,sys

DIR=Path(__file__).resolve().parent
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(a,b):return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def det(a,b,c):return dot(a,cross(b,c))

def weights(points):
    n=len(points);verts={}
    for i,j,k in combinations(range(n),3):
        a,b,c=[points[h] for h in (i,j,k)];den=det(a,b,c)
        if not den:continue
        v=tuple(F(sum(col),den) for col in zip(cross(b,c),cross(c,a),cross(a,b)))
        sl=[1-dot(t,v) for t in points]
        if min(sl)>=0:verts[v]={h for h,s in enumerate(sl) if s==0}
    pieces=[]
    for i in range(n):
        vs=[v for v in verts if i in verts[v]]
        assert len(vs)>=3
        mid=tuple(sum(col)/len(vs) for col in zip(*vs))
        mass=0;sm=[0]*3
        for u,v in combinations(vs,2):
            if len(verts[u]&verts[v])<2:continue
            a=abs(det(mid,u,v));assert a>0
            mass+=a
            for c in range(3):sm[c]+=a*(mid[c]+u[c]+v[c])/3
        pieces.append((mass,[x/mass for x in sm]))
    V=sum(m for m,_ in pieces);g=[sum(m*y[c] for m,y in pieces)*3/(4*V) for c in range(3)]
    b=[1-dot(t,g) for t in points];assert min(b)>0
    # Cone mass must be recomputed about g. Area stays fixed.
    H=[3*m*h/V for h,(m,_) in zip(b,pieces)]
    S=[[H[k]*(1-dot(t,y))/h for t,h in zip(points,b)] for k,(_,y) in enumerate(pieces)]
    return H,S

def leftovers(H,S):
    return [[sum(x*y for x,y in zip(S[j],col))+S[j][i]-4*H[j] for i,col in enumerate(zip(*S))] for j in range(len(S))]

def physical_example():
    data=json.loads((DIR.parent/'nine-grams/three_dimensional.json').read_text())
    H,S=weights(data['points'])
    assert sum(H)==3 and all(sum(col)==3 for col in zip(*S))
    assert all(v==0 for row in leftovers(H,S) for v in row)
    print('All 81 homogeneous facet-matrix identities passed exactly.')

def relaxed_example():
    sys.path.insert(0,str(DIR.parent/'nine-ray-path'))
    from basis import model
    d=json.loads(gzip.decompress((DIR.parent/'nine-ray-path/barrier-f012345678-6.json.gz').read_bytes()))
    keys=model(d['j'],d['name'])[0]
    idx={k:t for t,k in enumerate(keys)}
    def val(k,i,j):
        return F(d['numerators'][45*idx[k,i,j]],d['denominator']) if (k,i,j) in idx else F(0)
    H=[val(k,0,0) for k in range(9)]
    S=[[val(k,0,i+1) for i in range(9)] for k in range(9)]
    R=leftovers(H,S)
    largest=max((abs(R[k][i]),k,i) for k in range(9) for i in range(9))
    print('Relaxed model violates',sum(x!=0 for row in R for x in row),'of 81 identities.')
    print('Largest absolute residual at facet and slack',largest[1:], 'is between',
          int(1000*largest[0]),'and',int(1000*largest[0])+1,'thousandths.')
    assert largest[0]>0

if __name__=='__main__':
    physical_example();relaxed_example()
