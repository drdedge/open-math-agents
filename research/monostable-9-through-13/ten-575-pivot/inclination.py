"""Certified inclination and norm ranges of label 4 relative to its parent 1."""
from fractions import Fraction as F
from functools import cache
from shape205 import cosine

ANGLES = (18,20,22,24,26,28,30,16,14,12,10,8,6,4,2,0,*range(1,50,2))

@cache
def path(angle,count):
    return max(0,cosine(F(angle,count))[1])**count

@cache
def static(alpha):
    sec = 1/cosine(alpha)[0]
    t = sec*cosine(90-alpha)[1]
    return sec, (-1+F(231,100)*t,sec*path(180-alpha,2),sec*path(180-alpha,3))

@cache
def projections(lo,hi,alpha):
    rem = 180-max(abs(lo-alpha),abs(hi-alpha))
    sec, outside = static(alpha)
    return outside, tuple(sec*path(rem,m+1) for m in range(6))

def check(clipped):
    # From the root equation s1 >= 1/(3 F(7,90)).
    assert (3*path(90,7))**2-1 < F(231,100)**2
    assert F(633,1000)**2 > F(2,5)
    for case in ('edge','norm','dot','angle'):
        for k in range(900):
            lo,hi = F(k,10),F(k+1,10)
            n = cosine(lo)[1]
            if case == 'edge':
                n *= F(23,25)
            elif case == 'norm':
                n = min(n,F(633,1000))
            elif case == 'dot' and cosine(hi)[0]>0:
                n = min(n,F(41,100)/cosine(hi)[0])
            elif case == 'angle' and hi <= 50:
                continue
            for alpha in ANGLES:
                outside, factors = projections(lo,hi,alpha)
                high = sorted([*outside,*[n*c for c in factors]],reverse=True)
                if 10*high[0]+10*high[1]+7*high[2]<9:
                    break
            else:
                raise AssertionError((case,lo,hi))
    # If gamma <= 20 degrees, label 3 is reached by two steps from label 1.
    max_tip = static(6)[0]*path(174-20,3)/(F(23,25)*cosine(20)[0])
    assert clipped + F(10,27)*max(F(0),max_tip-F(7,25)) < F(1,3)
    print('20 < angle(1,4) < 50 degrees, X44 > 23 X14 / 25, X44 > 2 X11 / 5, X14 > 41 X11 / 100.')
