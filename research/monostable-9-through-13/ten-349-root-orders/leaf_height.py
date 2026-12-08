"""Every depth-five leaf lies below -49/200 on the normalized root axis."""
from fractions import Fraction as F
from math import isqrt


def trig(q):
    d=(1+q*q)**2
    return (1-6*q*q+q**4)/d, 4*q*(1-q*q)/d


def sqrt_up(x):
    scale=10**6
    return F(isqrt(int(scale**2*x))+1,scale)


def main():
    t=F(1,2)
    height=F(49,200)
    penalties=[(u,sqrt_up((1-u)**2+t*t)) for u in (F(k,20) for k in range(14,21))]
    length=sqrt_up(1+t*t)
    for i in range(6160,8210):
        q=F(i,10000)
        cb,sb=trig(F(i+1,10000))
        nmax=1/(1+q*q)**2
        leaf=nmax*(length-cb-t*sb)/2
        # For the putative high child use w+u*root and then subtract u*z.
        restricted=min(nmax*max(0,L+(u-1)*cb-t*sb)/2+u*height for u,L in penalties)
        caps=sorted([leaf,leaf,restricted]+[F(553,2000)]*7,reverse=True)
        assert 10*caps[0]+10*caps[1]+7*caps[2] < 9
    print('Tree 349: every depth-five leaf has root projection < -49/200.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    main()
