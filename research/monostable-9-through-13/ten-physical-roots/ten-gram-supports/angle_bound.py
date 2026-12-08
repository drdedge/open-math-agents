"""A dimension-independent moment cap excludes the depth-five tail in shape 205."""
from fractions import Fraction as F
from functools import cache
from math import factorial

@cache
def cosine(angle):
    """Rational enclosure of cos(angle) for degrees between 0 and 180."""
    if angle>90:
        low,high=cosine(180-angle)
        return -high,-low
    if angle==90:return F(0),F(0)
    x=F(angle)*314159265/(180*10**8)
    s=sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(11))
    e=x**22/factorial(22)+F(1,10**8)
    # Coarsen outward before the downstream products.
    q=10**8
    return F(max(0,(s-e)*q//1),q),F(min(q,-(-(s+e)*q//1)),q)

def verify():
    def atan(q):
        s=sum(F((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(8))
        return s,s+F(1,17*q**17)
    al,au=atan(5);bl,bu=atan(239)
    assert F(314159265,10**8)<16*al-4*bu<=16*au-4*bl<F(314159266,10**8)
    alpha=F(9)
    c,s=cosine(alpha),cosine(90-alpha)
    sec=1/c[0];tanlo=s[0]/c[1]
    shallow=sec*cosine((180-alpha)/4)[1]**4
    highest=F(0)
    for k in range(1800):
        l=F(k,10);r=F(k+1,10)
        sinlo=min(cosine(abs(90-l))[0],cosine(abs(90-r))[0])
        factor=-cosine(r)[0]-tanlo*sinlo
        n=cosine(l/4)[1]**4
        one=n*max(0,factor,(factor+sec)/2)
        two=n*max(0,(3*factor+sec)/2)
        bound=max(shallow,(2*one+3*shallow)/5,(2*two+shallow)/5)
        highest=max(highest,bound)
    assert highest<F(1,3)
    return highest

if __name__=='__main__':
    cap=verify()
    print('verified 1800 inclinations; upper bound',cap,'< 1/3')
