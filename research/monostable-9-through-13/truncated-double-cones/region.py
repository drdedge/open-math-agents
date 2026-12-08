import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from interval import *
def coeffs(m):
    return [v for vals in zip(*(gaps(F(3,4)+F(i,16),m) for i in range(5)))for v in bern(list(vals))]
def clip(P,A):
    def f(p):return A[0]+dot(A[1:],p)
    Q=[]
    for p,q in zip(P,P[1:]+P[:1]):
        a,b=f(p),f(q)
        if a>=0:Q.append(p)
        if a*b<0:Q.append(tuple((a*y-b*x)/(a-b)for x,y in zip(p,q)))
    return Q
def region():
    Z,U,V=[coeffs(m)for m in [(F(0),F(0)),(F(1),F(0)),(F(0),F(1))]]
    A=[(c,u-c,v-c)for c,u,v in zip(Z,U,V)]
    R=[tuple(map(F,p))for p in P]
    for row in A:R=clip(R,row)
    assert R and all(c+dot((a,b),p)>=0 for c,a,b in A for p in R)
    return R
if __name__=='__main__':
    R=region()
    print('midpoint region vertices', [(str(x),str(y)) for x,y in R])
    area=sum(x*v-y*u for (x,y),(u,v) in zip(R,R[1:]+R[:1]))/2
    print('area',area,float(area))
