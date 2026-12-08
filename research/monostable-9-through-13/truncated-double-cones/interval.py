"""Uniform all-metric obstruction for a three-parameter capped double cone."""
from fractions import Fraction as F
from math import comb
from itertools import product
P=[(-5,-2),(1,-4),(6,-1),(5,2),(0,5),(-4,3)]
edges=list(zip(P,P[1:]+P[:1]))
w=[x*v-y*u for (x,y),(u,v) in edges]
p0=[sum(h*(p[i]+q[i]) for h,(p,q) in zip(w,edges))/F(3*sum(w)) for i in (0,1)]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def gaps(t,m):
    I=t-t*t+t**3/3; J=t*t/2-2*t**3/3+t**4/4
    V=F(1,3)+I
    M=[(3*p+x)/12+(I-J)*p+J*x for p,x in zip(p0,m)]+[J-F(1,12)]
    verts=[(*m,-1)]+[(*p,0)for p in P]+[(*(p[i]+t*(m[i]-p[i])for i in range(2)),t)for p in P]
    rows=[((0,0,1),t)]
    for p,q in edges:
        n=q[1]-p[1],p[0]-q[0];h=dot(n,p)
        for s in (-1,1):rows.append(((*n,s*(h-dot(n,m))),h))
    c=F(7,10)
    return [h*V-(1+c)*dot(n,M)+c*V*dot(n,v) for n,h in rows for v in verts]
def bern(values):
    # Interpolate degree <=4 at 0,1/4,...,1 by forward differences.
    p=[F(0)]*5;basis=[F(1)]
    for k in range(5):
        for j,x in enumerate(basis):p[j]+=values[0]*x
        values=[y-x for x,y in zip(values,values[1:])]
        nxt=[F(0)]*(len(basis)+1)
        for j,x in enumerate(basis):nxt[j]-=k*x/(k+1);nxt[j+1]+=4*x/(k+1)
        basis=nxt
    return [sum(p[j]*F(comb(k,j),comb(4,j))for j in range(k+1))for k in range(5)]
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    for width in [F(1,4),F(1,2),F(3,4),F(1)]:
        for cut in [F(3,4),F(4,5),F(5,6),F(7,8)]:
            bounds=[]
            for x,y in product([-width,width],repeat=2):
                ts=[cut+(1-cut)*F(i,4)for i in range(5)]
                bounds.extend(v for vals in zip(*(gaps(t,(x,y))for t in ts))for v in bern(list(vals)))
            if min(bounds)>=0:
                print('midpoint box radius',width,'cut',cut,'min coefficient',min(bounds),flush=True)
                break
