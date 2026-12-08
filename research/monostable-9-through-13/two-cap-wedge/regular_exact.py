"""Rational interval proof for the true regular bases, independent of sampled trigonometry."""
from fractions import Fraction as F
from functools import lru_cache
from math import ceil,floor
S=10**8
def arctan(x):
    total=F(0)
    for k in range(14):total+=(-1)**k*x**(2*k+1)/(2*k+1)
    return total,total+x**29/29
p,q=arctan(F(1,5));r,t=arctan(F(1,239))
PI=(F(31415926535,10**10),F(31415926536,10**10))
assert PI[0]<16*p-4*t<=16*q-4*r<PI[1]
def neg(z):return -z[1],-z[0]
def product(x,y):
    z=[a*b for a in x for b in y]
    return min(z)//S,-((-max(z))//S)
def interval(x):return floor(x*S),ceil(x*S)
def reciprocal(z):assert z[0]>0;return S*S//z[1],-((-S*S)//z[0])
@lru_cache(None)
def cosine(x):
    x=x%2
    if x>1:return cosine(2-x)
    if x>F(1,2):return neg(cosine(1-x))
    # On [0,pi/2], the alternating cosine sums through terms 9 and 10
    # bound cosine from below and above. Quantize outward after each bound.
    def trunc(y,n):
        s=F(1);t=F(1)
        for j in range(1,n+1):
            t=-t*y*y/((2*j-1)*(2*j));s+=t
        return s
    return floor(S*trunc(PI[1]*x,9)),ceil(S*trunc(PI[0]*x,10))
@lru_cache(None)
def arc(x,y):
    a=cosine(x);b=cosine(y);l=min(a[0],b[0]);h=max(a[1],b[1])
    for k in range(ceil(x),floor(y)+1):
        if k%2:l=-S
        else:h=S
    return l,h
def ab(x):return max(abs(z)for z in x)
@lru_cache(None)
def wall_arcs(n,lo,hi):
    result=[]
    for j in range(n):
        t=F(2*j,n)
        result.append((arc(lo-t,hi-t),ab(arc(F(1,2)-hi+t,F(1,2)-lo+t))))
    return result
@lru_cache(None)
def shear_arcs(n,lo,hi):return [ab(arc(lo-F(2*j,n),hi-F(2*j,n)))for j in range(n)]
def run(n):
    ca=cosine(F(1,n));sa=cosine(F(1,2)-F(1,n));sec=reciprocal(ca)
    ss=product(sec,sec);lam=((2*S+ss[0])//12,-((-(2*S+ss[1]))//12));tangent=product(sa,sec)[0]
    stack=[((F(0),F(1)),(F(0),F(1,n)),(F(0),F(1)),0)];closed=0;deep=0
    while stack:
        rho,psi,delta,depth=stack.pop()
        ri=floor(rho[0]*S),ceil(rho[1]*S);k=product(ri,lam)
        def amp(r,l):
            p=product(product((r,r),(r,r)),(l,l));return product((r,r),reciprocal((S+p[0],S+p[1])))
        A=(amp(ri[0],lam[1])[0],amp(ri[1],lam[0])[1])
        M=reciprocal((S-k[1],S-k[0]))[1]+A[1]
        w=wall_arcs(n,*psi);sh=shear_arcs(n,*delta)
        cert=0
        for (co,si),h in zip(w,sh):
            if k[1]*si>=tangent*S:continue
            kk=product(k,co);g=reciprocal((S-kk[1],S-kk[0]))[0]+product(A,co)[0]
            if M*h<g*S:cert+=1
        if cert>=2:closed+=1;deep=max(deep,depth);continue
        if depth>=28:raise RuntimeError((n,rho,psi,delta))
        b=[rho,psi,delta];i=max(range(3),key=lambda j:(b[j][1]-b[j][0])*[1,2,4][j])
        a,z=b[i];mid=(a+z)/2
        for pair in [(a,mid),(mid,z)]:
            bb=b.copy();bb[i]=pair;stack.append((*bb,depth+1))
    return closed,deep
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions for replay.')
    for n in range(7,16):
        c,d=run(n);print(n,c,'boxes, maximum depth',d,flush=True)
