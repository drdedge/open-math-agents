"""Certify the first-moment obstruction for four nonaxial rotation orbits."""
from math import factorial
from fractions import Fraction as F
from functools import lru_cache
from collections import Counter
Q=10**6
# Rational enclosures of cos(k*pi/180); 3.14159265 < pi < 3.14159266.
@lru_cache(None)
def cosine(k):
    if k>90:
        lo,hi=cosine(180-k)
        return -hi,-lo
    x=F(k*314159265,180*10**8)
    val=sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(11))
    err=x**22/factorial(22)+F(1,10**8)
    return max(0,int((val-err)*Q)-1),min(Q,int((val+err)*Q)+1)
def sinrange(l,h):
    return min(cosine(abs(90-l))[0],cosine(abs(90-h))[0]),cosine(max(0,90-h,l-90))[1]
def ceildiv(a,b):return -(-a//b)
def bound(box):
    # Each of the five signed increments is positive by Jensen.
    L,H=map(list,zip(*box))
    for i in range(5):
        L[i]=max(L[i],180-sum(H)+H[i])
        H[i]=min(H[i],180-sum(L)+L[i])
        if L[i]>H[i]:return 'sum'
    C=[cosine(l)[1] for l in L]
    prod=Q
    for c in C:prod=ceildiv(prod*c,Q)
    if 3*prod<Q:return 'product'
    rings=[]
    mag=Q
    for i in range(4):
        mag=ceildiv(mag*C[i],Q)
        l=max(sum(L[:i+1]),180-sum(H[i+1:]))
        h=min(sum(H[:i+1]),180-sum(L[i+1:]))
        sl,sh=sinrange(l,h)
        # Reciprocal magnitude bounded above by 3 times suffix cosine product.
        v=3*Q
        for c in C[i+1:]:v=ceildiv(v*c,Q)
        rings.append((Q**2//mag,v,cosine(h)[0],sl,sh))
    N=8
    neg=pos=0
    for j in range(3*N):
        lower=None
        upper=None
        for u,v,c,sl,sh in rings:
            radius=max(0,(N*u+min(c*j,c*(j+1)))*Q//(N*sh))
            lower=radius if lower is None else min(lower,radius)
            if sl and j<N:
                radius=max(0,ceildiv((N*v-min(c*j,c*(j+1)))*Q,N*sl))
                upper=radius if upper is None else min(upper,radius)
        neg+=(2*j+1)*lower**2
        if j<N:
            assert upper is not None
            pos+=(2*j+1)*upper**2
    # pi > 3 and 3 sqrt(3) < 5.2
    if 15*neg>26*pos:return 'moment'
    i=max(range(5),key=lambda j:H[j]-L[j])
    assert H[i]-L[i]>1,(L,H)
    m=(L[i]+H[i])//2
    left=list(zip(L,H));right=left.copy()
    left[i]=(L[i],m);right[i]=(m,H[i])
    visit(left);visit(right)
    return 'split'
counts=Counter()
def visit(box):counts[bound(box)]+=1
if __name__=='__main__':
    # Jensen bounds each angle between 15 and 55 degrees:
    # at 15 or 55, cos(a) cos((180-a)/4)^4 < 1/3.
    # Avoid nonintegral lookup by using the floor of the other angle.
    for a in [15,55]:
        assert 3*cosine(a)[1]*cosine((180-a)//4)[1]**4<Q**5
    visit([(15,55)]*5)
    print(counts)
