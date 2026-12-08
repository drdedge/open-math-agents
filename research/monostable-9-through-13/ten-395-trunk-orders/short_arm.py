"""Order 8937 forces E.a3 < -1/5, by the support in direction -u-11E/20."""
from fractions import Fraction as F


def trig(q):
    d = (1 + q*q)**2
    return (1 - 6*q*q + q**4)/d, 4*q*(1 - q*q)/d


def main():
    t = F(11, 20)
    length = F(11413, 10000)
    assert length**2 > 1 + t*t
    # The positive root on [1/2,1] of T3(x)=-1/|w| controls the depth-two cap.
    x = F(16, 25)
    assert 4*x**3 - 3*x > -1/length and length*x**3 < F(3, 10)

    for i in range(493, 800):
        a, b = F(i, 1000), F(i+1, 1000)
        ca, _ = trig(a)
        cb, sb = trig(b)
        assert cb < ca < 0 and sb > 0
        # cos(theta) and sin(theta) both decrease over this quadrant.
        # z7 >= z3 >= -1/4 gives n<=-1/(4 cos(theta)).
        nmax = min(1/(1 + a*a)**2, -1/(4*ca))
        assert nmax*(length - cb - t*sb)/2 < F(317, 1000)
    # With all other supports below 317/1000 and mu_03 <= 10/27,
    # the root average 1/3 bounds the tilted support of 3 from below.
    bound = (9 - 17*F(317, 1000))/10
    assert bound == F(3611, 10000)
    assert (bound - F(1, 4))/t > F(1, 5)
    print('Prefix 8937 forces -z3-11(E.a3)/20 > 3611/10000 and E.a3 < -1/5.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    main()
