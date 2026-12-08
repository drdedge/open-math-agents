"""Integrate products of slacks with a piecewise affine minimum."""
from fractions import Fraction as F
from pathlib import Path
import runpy

base = runpy.run_path(str(Path(__file__).with_name('physical.py')))
faces, fan, clip = base['faces'], base['fan'], base['clip']
det, sub, dot = base['det'], base['sub'], base['dot']


def verify(A,S):
    fs=faces(A)
    n=len(A)
    total=sum(w for face in fs for w,_ in fan(face))
    c=[F(0)]*n
    raw=[[F(0)]*n for _ in S]
    p=[F(0)]*len(S)
    products=[[F(0)]*n for _ in A]
    for j,face in enumerate(fs):
        for k,i in enumerate(S):
            poly=face
            for other in S:
                if other!=i:
                    poly=clip(poly,sub(A[i],A[other]))
            for t in range(1,len(poly)-1):
                tri=(poly[0],poly[t],poly[t+1])
                w=abs(det(*tri))/total
                fv=[[1-dot(a,x) for x in tri] for a in A]
                gv=fv[i]
                p[k]+=w
                c[j]+=w*sum(gv)/3
                for l,lv in enumerate(fv):
                    raw[k][l]+=w*sum(lv)/3
                    products[l][j]+=w*(sum(lv)*sum(gv)+dot(lv,gv))/12
    q=(1+3*sum(c))/4
    P=[[(pi+3*r)/4 for r in row] for pi,row in zip(p,raw)]
    assert sum(P[k][i] for k,i in enumerate(S))==q
    for l,row in enumerate(products):
        assert all(row[h]==0 for h in set(S)|{l})
        assert all(0<=d<=4*x for d,x in zip(row,c))
        assert sum(cell[l] for cell in P)==1
        for pi,cell in zip(p,P):
            assert pi/4<=cell[l]<=13*pi/4
            assert (4*pi-cell[l])**3>=27*pi**4
        for z in range(3):
            assert 3*sum(d*a[z] for d,a in zip(row,A))==-q*A[l][z]-sum(
                cell[l]*A[i][z] for cell,i in zip(P,S))
    return n


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    A=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1),
       (F(3,5),F(3,5),0),(-F(3,5),-F(3,5),0),
       (F(2,3),-F(2,3),0),(-F(2,3),F(2,3),0)]
    count=sum(verify(A,S) for S in [(0,3),(0,2,7),(6,7),(4,5,9)])
    print(f'{count} exact product-gradient identities verified.')
