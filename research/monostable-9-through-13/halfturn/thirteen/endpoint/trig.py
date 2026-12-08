"""Enclose the axial and longitudinal coefficients of a five-orbit blocker chain."""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial,ceil,floor
import sys
GRID=32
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
