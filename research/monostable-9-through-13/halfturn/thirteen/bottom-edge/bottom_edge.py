from fractions import Fraction as F
from functools import lru_cache
from math import factorial,ceil,floor
S=10**12
PILO=F(3141592653589793,10**15)
def check_pi():
    def arctan(t):
        low=sum((-1)**j*t**(2*j+1)/(2*j+1) for j in range(18))
        return low,low+t**37/37
    a,b=arctan(F(1,5));c,d=arctan(F(1,239))
    assert PILO < 16*a-4*d < 16*b-4*c < PILO+F(1,10**15)
check_pi()
@lru_cache(None)
def trig(angle):
    if angle<0:return trig(-angle)
    if angle>90:
        l,h=trig(180-angle)
        return -h,-l
    x=floor(S*PILO*angle/180)
    # Taylor at x/S differs by <2/S from the desired cosine; each floor costs <1/S.
    terms=[S*x**(2*j)//(S**(2*j)*factorial(2*j)) for j in range(13)]
    lo=sum((-1)**j*terms[j] for j in range(12))-16
    hi=lo+terms[12]+32
    return F(lo,S),F(hi,S)

def threshold(d):
    return 2*d*(2*d-1)/(3*d*d-2*d+1)

def main():
    if not __debug__:raise RuntimeError('Enable assertions.')
    low,high=F(347,1000),F(481,1000)
    # T'(d)=−2(d²−4d+1)/(3d²−2d+1)^2, positive throughout the band.
    assert low**2-4*low+1 < 0 and high<2
    for i in (1,2,3):
        gaps=[]
        for k in range(1800):
            a,b=F(k,10),F(k+1,10)
            U=max(0,trig(a/i)[1])**i
            V=max(0,trig((180-b)/(7-i))[1])**(7-i)
            D=min(high,U*V)
            if D<low:continue
            gaps.append(min(F(0),U*trig(b)[0])-threshold(D))
        tick=min(gaps)*10**6
        print('orbit',i,'boxes',len(gaps),'gap at least',tick.numerator//tick.denominator,'millionths',flush=True)
        assert min(gaps)>F(1,1000)
if __name__=='__main__':main()
