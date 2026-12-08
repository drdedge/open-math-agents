"""Rational interval proof for the axial and horizontal components at node 6."""
from fractions import Fraction as F


def certify(left, right, depth):
    tilt = F(16,25)
    length_upper = F(11873,10000)
    assert length_upper**2 > 1 + tilt**2
    # C/D = cos(theta), B/D = sin(theta), D = (1+q²)², q = tan(theta/4).
    d_lo = (1+left**2)**2
    d_hi = (1+right**2)**2
    c_lo = 1-6*right**2+left**4
    c_hi = 1-6*left**2+right**4
    b_lo = 4*left*(1-right**2)
    h_hi = length_upper*d_hi-c_lo-tilt*b_lo
    if 3*h_hi < 2*d_lo**2:
        return 1
    if (left > F(77,125) and right < F(821,1000)
        and -2*c_hi > 3*F(5,16)*h_hi
        and 2*b_lo > 3*F(13,100)*h_hi
        and 2*d_lo > 3*F(5,14)*h_hi):
        return 1
    assert depth < 23
    midpoint = (left+right)/2
    return certify(left,midpoint,depth+1) + certify(midpoint,right,depth+1)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    assert F(16,25)**2 < F(100,243)
    cells = certify(F(0),F(1),0)
    print('Verified',cells,'rational intervals: -z6 > 5/16, |b6| > 13/100 and |a6| > 5/14.')
