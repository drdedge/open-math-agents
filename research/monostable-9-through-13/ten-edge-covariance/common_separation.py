"""Nine-facet test separating common mass from capped individual and pair bounds."""
from fractions import Fraction as F
from itertools import combinations, pairwise
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
g = runpy.run_path(str(HERE/'crease_sharpness.py'))
s = runpy.run_path(str(HERE/'subset_masses.py'))
det, sub = g['determinant'], g['vec']
dot = s['LIB']['dot']
cross = s['LIB']['cross']


def check():
    eps, eta = F(1,100), F(1,20)
    tri = [(0,0),(3,0),(0,3)]
    upper = [(x,y,1) for x,y in tri]
    lower = [(x,y,-1) for x,y in tri]
    hi,lo = (1,1,1+eps),(1,1,-1-eta)
    faces=[]
    for i,j in pairwise([0,1,2,0]):
        faces.extend(([lower[i],lower[j],upper[j],upper[i]],
                      [upper[i],upper[j],hi],[lower[j],lower[i],lo]))
    interior=(1,1,0)
    volume=F(0)
    first=[F(0)]*3
    ns=[]
    centers=[]
    for face in faces:
        a,b,c=face[:3]
        n=cross(sub(b,a),sub(c,a))
        assert all(dot(n,sub(v,a))<=0 for v in lower+upper+[hi,lo])
        ns.append(n)
        w=F(0); moment=[F(0)]*3
        for b,c in pairwise(face[1:]):
            v=det(sub(a,interior),sub(b,interior),sub(c,interior))
            w+=v
            for k in range(3):
                moment[k]+=v*F(a[k]+b[k]+c[k],3)
        volume+=w
        centers.append(tuple(x/w for x in moment))
        for k in range(3):
            first[k]+=(3*moment[k]+w*interior[k])/4
    o=tuple(v/volume for v in first)
    assert o[:2]==(1,1)
    h=[]; A=[]
    for n,face in zip(ns,faces):
        a=face[0]
        height=dot(n,sub(a,o))
        A.append(tuple(F(q,height) for q in n))
        h.append(sum(det(sub(a,o),sub(b,o),sub(c,o)) for b,c in pairwise(face[1:]))/volume)
    assert sum(h)==1
    delta=F(1,24)
    shift=[]
    for idx,face in enumerate(faces):
        if idx%3==0:
            shift.append((0,0,0))
            continue
        sign=1 if idx%3==1 else -1
        step=-delta if sign==1 else delta*eps/eta
        dx,dy=(1-F(face[0][k]+face[1][k],2) for k in range(2))
        shift.append((step*dx,step*dy,eps*step if sign==1 else -eta*step))
    extra=-sum(w*v[2] for w,v in zip(h,shift))/sum(h[::3])
    for j in range(0,9,3):
        shift[j]=(0,0,extra)
    changed=[tuple(x+b-c for x,b,c in zip(y,d,o)) for y,d in zip(centers,shift)]
    M=[s['source_row'](a,changed,h) for a in A]
    assert all(sum(w*c[k] for w,c in zip(h,changed))==0 for k in range(3))
    for i,row in enumerate(M):
        assert sum(row)==1 and row[i]==0
        assert all(0<=m<=min(F(10,27),4*w) for m,w in zip(row,h))
        assert all(3*sum(m*a[k] for m,a in zip(row,A))==-A[i][k] for k in range(3))
        assert sum(w*r[i] for w,r in zip(h,M))==h[i]
        assert all(3*sum(v*r[j] for v,r in zip(row,M))+row[j]==4*h[j] for j in range(9))
        s['check_subsets'](row,h)
    pair=min(sum(min(col) for col in zip(*rows)) for rows in combinations(M,2))
    triple=sum(min(col) for col in zip(*M[::3]))
    print('Minimum pair overlap',pair,'and three vertical sources',triple)
    assert pair>=F(1,3) and triple<F(1,9)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    check()
