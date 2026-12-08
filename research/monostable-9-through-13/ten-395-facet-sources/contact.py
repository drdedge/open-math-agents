"""Exact consequences at the supported root-opposite contact of facet 8."""
from fractions import Fraction as F


def main():
    c = F(67,125)
    assert (4-c)**2 < 12
    lower = F(147,125)
    # y=-z8 lies between 29/80 and 27/64. All nonleaf contacts
    # have s_j(x)>=1-1/(4y), since z_j>=z3>=-1/4 for prefix 8937.
    assert 20*F(29,80)+7*F(1,4)==9
    for i in range(1000):
        a = F(29,80) + F(i,1000)*(F(27,64)-F(29,80))
        b = a + (F(27,64)-F(29,80))/1000
        d = 1-1/(4*a)
        t = 3*d/(8+d)
        assert (1+1/b) > lower*(3-2*(1-c)*t)
    print('For prefix 8937, mean_8(s0) > 147/125.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    main()
