"""A leaf above its parent's root height has a one-sided tilted-support bound."""
from fractions import Fraction as F
from pathlib import Path
import runpy


def main():
    trig = runpy.run_path(str(Path(__file__).with_name('short_arm.py')))['trig']
    t, length = F(3,20), F(10112,10000)
    assert length**2 > 1+t*t
    half = F(3,40)
    assert half**2 > (1-1/length)/2
    assert length*(1+half)**2/4 < F(293,1000)
    for prefix, start, zcap in [('8793',600,F(3,10)), ('8796',650,F(159,500))]:
        # Suppose -z7<=zcap. All faces apart from 8 and 9 have this cap.
        other = max(F(293,1000), zcap-t*F(3,20))
        assert t*zcap < F(3,20) and other <= zcap
        for i in range(start,800):
            a,b = F(i,1000),F(i+1,1000)
            ca,_ = trig(a)
            cb,sb = trig(b)
            nmax = min(1/(1+a*a)**2, -zcap/ca)
            leaf = nmax*(length-cb-t*sb)/2
            top = sorted([leaf,zcap,other,other,other], reverse=True)
            assert 10*top[0]+10*top[1]+7*top[2] < 9
        print(f'Prefix {prefix} forces -z7 > {zcap}.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    main()
