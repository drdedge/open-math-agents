"""The depth-three predecessor has horizontal projection greater than one third."""
from fractions import Fraction as F
from pathlib import Path
import runpy


def main():
    trig = runpy.run_path(str(Path(__file__).with_name('short_arm.py')))['trig']
    t, length, half = F(17,100), F(101435,100000), F(8411,100000)
    assert length**2 > 1+t*t and half**2 > (1-1/length)/2
    short = F(2981,10000)
    assert length*(1+half)**2/4 < short
    for i in range(5*493,5*800):
        a,b = F(i,5000), F(i+1,5000)
        _,sa = trig(a)
        cb,sb = trig(b)
        # If e6<=1/3 then n <= sin(theta)/3 - cos(theta)/4.
        n = min(1/(1+a*a)**2, sa/3-cb/4)
        trunk = max(0, n*(-cb-t*sb))
        child = n*(length-cb-t*sb)/2
        top = sorted([short,short,short,trunk,child,child], reverse=True)
        assert 10*top[0]+10*top[1]+7*top[2] < 9
    print('Every tree-395 realization forces E.a6 > 1/3.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    main()
