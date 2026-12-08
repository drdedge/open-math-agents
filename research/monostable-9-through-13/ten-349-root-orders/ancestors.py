"""Horizontal projections of the first two ancestors on both depth-four trunks."""
from fractions import Fraction as F
from pathlib import Path
import runpy

trig=runpy.run_path(str(Path(__file__).with_name('leaf_height.py')))['trig']


def cubic_positive(a,x,n):
    # P(t)=(a+xt)^3-27nt is convex on [0,1]. Bound it below by
    # its tangent at each interval midpoint over the entire interval.
    assert a>0 and x>0
    for i in range(20):
        t=F(2*i+1,40)
        y=a+x*t
        if y**3-27*n*t<=abs(3*x*y*y-27*n)/40:
            return False
    return True


def main():
    for tree,lo,hi,b1,b2 in [(349,616,821,F(8,25),F(13,25)),(395,493,800,F(4,25),F(12,25))]:
        for i in range(lo,hi):
            a,b=F(i,1000),F(i+1,1000)
            ca,sa=trig(a)
            cb,sb=trig(b)
            x=-ca
            if tree==349:
                n=max(sb/3+x/4, 2/(3*(F(11873,10000)-cb-F(16,25)*sb)))
            else:
                n=F(37,100)
                for t,L,U in [(F(1,2),F(11181,10000),F(477,1700)),
                              (F(3,10),F(10441,10000),(9-10*F(3425,10000))/17),
                              (F(1,5),F(10199,10000),(9-7*F(308,1000))/20)]:
                    n=max(n,2*U/(L-cb-t*sb))
            if n>1/(1+a*a)**2:
                continue
            # Rounding the lower bound down makes the arithmetic smaller.
            n=F(int(n*10**6),10**6)
            assert n>F(1,8)
            assert cubic_positive(4*n-sa*b1,x,n)
            m=min(1,(1+x)/(4*x))
            assert 2*n-(1+x)*m+2*x*m*m > sa*b2
        print(f'Tree {tree}: first and second trunk ancestor horizontal projections exceed {b1} and {b2}.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    main()
