"""Outward rational angular boxes for all cross-arm dot products on shape 145."""
from fractions import Fraction as F
from functools import cache
from math import factorial
from bisect import bisect_right
import json
from pathlib import Path
Q=10**8
def up(a,b):return -(-a//b)
@cache
def cosbox(deg):
    if deg>90:
        l,h=cosbox(180-deg);return -h,-l
    if deg==90:return 0,0
    x=F(deg)*314159265/(180*10**8)
    f=sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(11))
    err=x**22/factorial(22)+F(1,10**8)
    return max(0,int((f-err)*Q)-1),min(Q,int((f+err)*Q)+1)
def cap(d,a,away):
    c=cosbox((180+(1 if away else -1)*a)/(d+1))[1]
    return up(c**(d+1),Q**(d-1)*cosbox(a)[0])
def constants():
    for a in (F(22),F(49)):
        assert 3*cosbox(a)[1]*cosbox((180-a)/4)[1]**4<Q**5
    for a in (F(4),F(13,4)):
        assert 3*cap(4,a,True)<Q
    assert 3*cap(3,F(15),False)<Q
    # Effective tilt when the terminal azimuths are separated by at most 155°.
    assert cosbox(F(75))[0]*cosbox(F(155,2))[0]*cosbox(F(13,4))[0]>cosbox(F(15))[1]*cosbox(F(90)-F(13,4))[1]*Q
    assert 1000*cosbox(F(90)-F(13,4))[1]<57*cosbox(F(13,4))[0]
    # The 10-degree tilt forces each terminal to carry at least .27 mass.
    c0=max(cap(4,F(10),True),cap(3,F(10),False))
    c1=cap(4,F(10),False)
    assert 3*(73*c0+27*c1)<100*Q
    # Axis tilt of -2a0-a7 has positive tangent between tan(4°) and tan(14°).
    assert cosbox(F(68))[0]*cosbox(F(4))[0]>5*cosbox(F(22))[1]*cosbox(F(86))[1]
    assert 347*cosbox(F(41))[1]*cosbox(F(14))[1]<1653*cosbox(F(49))[0]*cosbox(F(76))[0]
    assert 1000*cosbox(F(36))[1]**5<347*Q**5
LO,HI=zip(*(cosbox(F(i,4)) for i in range(721)))
NEGLO=[-u for u in LO]
def mul(a,b):return up(a*b,Q)
def powup(a,d):return up(a**d,Q**(d-1))
def box(k):
    return (LO[k+1],HI[k],min(LO[abs(360-k)],LO[abs(360-k-1)]),HI[max(0,360-k-1,k-360)])
def cdot(A,B,h):
    al,au,asl,asu=A;bl,bu,bsl,bsu=B
    axial=max(al*bl,al*bu,au*bl,au*bu)
    radial=(asu*bsu if h>=0 else asl*bsl)*h
    return up(axial*Q+radial,Q**2)
def phase_profiles(side):
    end=[]
    for k in range(360,720):
        T=box(k)
        den=-T[0]+up(side*57*T[3],1000)
        if den<=0:continue
        lower=Q**2//(3*den); upper=powup(HI[k//4],4)
        if lower<=upper:end.append((k,T,lower,upper,0))
    levels=[]
    for d in range(1,4):
        rows=[]; j=4-d
        for k in range(min(720,360*d)):
            T=box(k); upper=powup(HI[k//d],d)
            lower=Q+1;phi=0
            for k4,U,end_min,_,_ in end:
                dist=max(0,k4-k-1,k-k4-1)
                if dist>=360*j:continue
                denom=powup(HI[dist//j],j)
                m=end_min*Q//denom
                if m>upper:continue
                lower=min(lower,m)
                def ruled_out(angle):
                    cosine=cdot(T,U,HI[angle])
                    delta=max(0,bisect_right(NEGLO,-cosine)-1)
                    if delta>=360*j:return True
                    return mul(upper,powup(HI[delta//j],j))<end_min
                if phi==720 or ruled_out(phi):continue
                lo,hi=phi,720
                while hi-lo>1:
                    mid=(lo+hi)//2
                    if ruled_out(mid):hi=mid
                    else:lo=mid
                phi=hi
            if lower<=upper:rows.append((k,T,lower,upper,phi))
        levels.append(rows)
    return levels+[end]
def extrema():
    constants()
    arms=[phase_profiles(i) for i in (0,1)]
    out={}
    for side,X in enumerate(arms):
        for i,A in enumerate(X):
            for j,B in enumerate(arms[1-side]):
                if j<i-1:continue
                gap=Q**2;gram=-Q**2
                for _,T,lower,upper,phi in A:
                    for _,U,minimum,maximum,psi in B:
                        cosine=cdot(T,U,HI[max(0,620-phi-psi)])
                        support=mul(maximum if cosine>=0 else minimum,cosine)
                        delta=lower-support
                        gap=min(gap,delta*(lower if delta>=0 else upper))
                        gram=max(gram,support*(upper if support>=0 else lower))
                a=1+2*i+side;b=1+2*j+1-side
                assert gap>0,(a,b,gap)
                out[f'{a},{b}']=[gap//Q,up(gram,Q)]
    return out
if __name__=='__main__':
    print(json.dumps(extrema(),sort_keys=True))
