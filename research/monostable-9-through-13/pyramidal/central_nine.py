"""Verify exact separation of the nine-edge angular reach from a radius-2/5 disk."""
from fractions import Fraction as F
from math import comb

def prove():
    # 25(1+x^18+2x^9 T_9(x))-4, with y=T_9(x)=cos(theta).
    p={0:21,10:450,12:-6000,14:21600,16:-28800,18:12825}
    n=18
    coeff=[sum(F(v*comb(k,j),comb(n,j)) for j,v in p.items() if j<=k) for k in range(n+1)]
    def positive(c,depth):
        if min(c)>0:return 1,depth
        assert depth<12
        left=[c[0]];right=[c[-1]]
        for _ in range(n):
            c=[(a+b)/2 for a,b in zip(c,c[1:])]
            left.append(c[0]);right.append(c[-1])
        a,d=positive(left,depth+1);b,e=positive(list(reversed(right)),depth+1)
        return a+b,max(d,e)
    return positive(coeff,0)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions for replay.')
    leaves,depth=prove()
    print('Polynomial strictly positive on [0,1]:',leaves,'dyadic intervals, greatest depth',depth)
