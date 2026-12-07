"""Integer/Fraction positivity check for the signed affine-square needle constant."""
from fractions import Fraction as F
from math import comb
P=(1,5,15,-42,-45,105,21)
def chart(a,b):
    # coefficients of (1+t)^6 P((a+b*t)/(1+t))
    out=[F(0)]*7
    for degree,co in enumerate(P):
        for i in range(degree+1):
            for j in range(7-degree):
                out[i+j]+=co*comb(degree,i)*a**(degree-i)*b**i*comb(6-degree,j)
    return out
def check():
    for a,b in ((F(0),F(1,2)),(F(1,2),F(1))):
        assert all(v>0 for v in chart(a,b))
    assert all(sum(P[i]*comb(i,j) for i in range(j,7))>0 for j in range(7))
    return True
if __name__=='__main__':assert check();print('verified three signed-wall Bernstein charts')
