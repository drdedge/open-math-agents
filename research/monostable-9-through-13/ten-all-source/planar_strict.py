"""Strict rational capped weights by an inward move and exact polygon triangulation."""
from fractions import Fraction as F
from itertools import combinations
def cross(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def weights(A,h):
    candidates=[i for i in range(10)if i!=h];pts={}
    for i,j in combinations(candidates,2):
        for k in candidates:
            if k in (i,j):continue
            pt=tuple(10*A[i][d]+10*A[j][d]+7*A[k][d] for d in (0,1));pts[pt]=(i,j,k)
    def half(xs):
        out=[]
        for v in xs:
            while len(out)>=2 and cross(out[-2],out[-1],v)<=0:out.pop()
            out.append(v)
        return out[:-1]
    xs=sorted(pts);H=half(xs)+half(xs[::-1]);avg=[sum(3*A[i][d]for i in candidates)for d in (0,1)]
    for n in range(1,96):
        e=F(1,2**n)
        target=tuple((-9*A[h][d]-e*avg[d])/(1-e)for d in (0,1))
        for q,r in zip(H[1:],H[2:]):
            tri=(H[0],q,r);den=cross(*tri)
            b=[cross(tri[(i+1)%3],tri[(i+2)%3],target)/den for i in range(3)]
            if min(b)<0:continue
            m={i:e/9 for i in candidates}
            for t,v in zip(tri,b):
                for i,c in zip(pts[t],(10,10,7)):m[i]+=(1-e)*v*c/27
            assert sum(m.values())==1 and all(0<a<F(10,27)for a in m.values())
            assert all(sum(m[i]*A[i][d]for i in candidates)==F(-A[h][d],3)for d in (0,1))
            return m
    raise ValueError('could not find interior capped weights')
