"""Exact edge and facet first-moment coupling on a ten-face control."""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import json,sys
R=Path(__file__).resolve().parent
lib=R.parent/'ten-affine-controls'
sys.path.insert(0,str(lib))
from proof_core import dot, cross, det
def minus(a,b):return tuple(x-y for x,y in zip(a,b))
def mean(*vs):return tuple(F(sum(col),len(vs)) for col in zip(*vs))
def frac(v,d):return tuple(F(x,d) for x in v)
def geometry(raw,condition=True):
    # Rational invertible coordinates reduce disparities in the original normal lengths.
    p,q,r=max(combinations(raw,3),key=lambda z:abs(det(*z)))
    n=[frac((det(a,q,r),det(p,a,r),det(p,q,a)),det(p,q,r)) for a in raw]
    if not condition:n=raw
    vs={}
    for i,j,k in combinations(range(10),3):
        b,c,d=n[i],n[j],n[k];den=det(b,c,d)
        if not den:continue
        y=frac(tuple(map(sum,zip(cross(b,c),cross(c,d),cross(d,b)))),den)
        signs=[1-dot(a,y) for a in n]
        if min(signs)>=0:vs[y]={l for l,s in enumerate(signs) if s==0}
    masses=[0]*10;mom=[[0]*3 for _ in n];edges={}
    for i in range(10):
        face=[y for y,active in vs.items() if i in active]
        o=mean(*face)
        for x,y in combinations(face,2):
            common=(vs[x]&vs[y])-{i}
            if not common:continue
            j,=common
            if j>i:edges[i,j]=(x,y)
            d=abs(det(o,x,y))/6;masses[i]+=d
            for k,v in enumerate(mean(o,x,y)):mom[i][k]+=d*v
    V=sum(masses);c=[frac(row,m) for row,m in zip(mom,masses)]
    center=[sum(m*f[k] for f,m in zip(c,masses))*3/(4*V) for k in range(3)]
    h=[1-dot(a,center) for a in n];A=[frac(a,b) for a,b in zip(n,h)]
    H=[3*m*b/V for m,b in zip(masses,h)];c=[minus(y,center) for y in c]
    E={}
    for (i,j),(x,y) in edges.items():
        e=minus(y,x);v=cross(A[i],A[j]);k=next(k for k in range(3) if v[k])
        E[i,j]=abs(e[k]/v[k])/V,minus(mean(x,y),center)
    assert sum(H)==3 and all(sum(h*a[k] for h,a in zip(H,A))==0 for k in range(3))
    return A,H,c,E

def kernel(M):
    M=[list(map(F,row)) for row in M];n=len(M[0]);piv=[]
    for j in range(n):
        t=len(piv);i=next((i for i in range(t,len(M)) if M[i][j]),None)
        if i is None:continue
        M[t],M[i]=M[i],M[t];M[t]=list(frac(M[t],M[t][j]))
        for i,r in enumerate(M):
            if i!=t and r[j]:M[i]=[a-r[j]*b for a,b in zip(r,M[t])]
        piv.append(j)
    for free in set(range(n))-set(piv):
        x=[F(0)]*n;x[free]=1
        for i,j in enumerate(piv):x[j]=-M[i][free]
        yield x

def shift(A):
    # Unknown vectors d_i=H_i times the displacement of each facet centroid.
    rows=[]
    for i in range(10):rows.append([A[i][b] if j==i else 0 for j,b in product(range(10),range(3))])
    for b in range(3):
        for k in range(4):rows.append([(1 if k==3 else A[j][k]) if b==v else 0 for j,v in product(range(10),range(3))])
    for x in kernel(rows):
        D=[x[3*i:3*i+3] for i in range(10)]
        if any(sum(a[b]*a[d]*v[g] for a,v in zip(A,D)) for b,d,g in product(range(3),repeat=3)):return D
    raise ValueError('No separating null vector.')

def edge_check(A,H,c,E):
    for b,d in product(range(3),repeat=2):
        edge=[(w*(A[i][b]-A[j][b])*(A[i][d]-A[j][d]),m) for (i,j),(w,m) in E.items()]
        assert sum(z for z,m in edge)==2*sum(h*a[b]*a[d] for h,a in zip(H,A))
        for k in range(3):
            if sum(z*m[k] for z,m in edge)!=3*sum(h*a[b]*a[d]*y[k] for y,h,a in zip(c,H,A)):return False
    return True

def check_flow(A,H,c):
    h=[v/3 for v in H]
    M=[[w*(1-dot(a,y)) for y,w in zip(c,h)] for a in A]
    for i,row in enumerate(M):
        assert sum(row)==1 and row[i]==0
        assert all(0<x<=min(F(10,27),4*h[j]) for j,x in enumerate(row) if i!=j)
        assert sum(w*r[i] for w,r in zip(h,M))==h[i]
        assert all(3*sum(x*a[k] for x,a in zip(row,A))==-A[i][k] for k in range(3))
        assert all(3*sum(row[l]*M[l][j] for l in range(10))+row[j]==4*h[j] for j in range(10))
    assert all(0<v<=F(1,4) for v in h)
def test(path):
    parents,raw=json.loads(path.read_text())
    A,H,c,E=geometry(raw);assert edge_check(A,H,c,E);check_flow(A,H,c)
    D=shift(A)
    # Choose a rational interior perturbation respecting every upper and lower bound.
    bound=F(1)
    for i,a in enumerate(A):
        for j,(y,d,h) in enumerate(zip(c,D,H)):
            if i==j:continue
            u=h*(1-dot(a,y))/3;du=-dot(a,d)/3
            if du>0:bound=min(bound,(min(F(10,27),4*h/3)-u)/du)
            if du<0:bound=min(bound,-u/du)
    assert bound>0
    altered=[tuple(v+bound*dv/(2*h) for v,dv in zip(y,d)) for y,d,h in zip(c,D,H)]
    check_flow(A,H,altered)
    assert not edge_check(A,H,altered,E)
    print(path.parent.parent.name, path.stem, len(E), 'edges; true tensor verified, perturbed tensor rejected.')

def row_separator():
    d=F(10,19)
    raw=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),
         (d,d,0),(-d,d,0),(-d,-d,0),(d,-d,0),(0,0,1),(0,0,-1)]
    A,H,c,E=geometry(raw,condition=False)
    assert edge_check(A,H,c,E)
    offsets=[F(9,10),F(9,10),F(-9,10),F(-9,10),0,0,0,0,0,0]
    altered=[(v[0],v[1],v[2]+z) for v,z in zip(c,offsets)]
    check_flow(A,H,altered)
    h=[v/3 for v in H]
    mu=[mass*(1-dot(A[8],v)) for mass,v in zip(h,altered)]
    outgoing=sum(p*a[0]**2 for p,a in zip(mu,A))
    stationary=sum(p*a[0]**2 for p,a in zip(h,A))
    assert 3*outgoing<stationary
    print('Ten-face prism: three times outgoing axial second moment',3*outgoing,
          'is less than stationary axial second moment',stationary)

def main():
    if not __debug__:raise RuntimeError('Assertions required')
    row_separator()
    families=[(lib/'inputs',[324,341,707,712,713,715,716,717,718]),
              (lib.parent/'ten-affine-seven/inputs',[545,546,547]),
              (lib.parent/'ten-conditioned/controls',[545,546,547])]
    for folder,indices in families:
        for k in indices:test(folder/f'{k}.json')
if __name__=='__main__':main()
