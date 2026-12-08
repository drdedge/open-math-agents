"""Two extra tilted directions enclose the inclination and length of the tree-395 trunk."""
from fractions import Fraction as F
from pathlib import Path
import runpy

positive = runpy.run_path(str(Path(__file__).with_name('trunk.py')))['positive_between']
D = [1, 0, 2, 0, 1, 0, 0, 0, 0]
D2 = [1, 0, 4, 0, 6, 0, 4, 0, 1]
C = [-1, 0, 6, 0, -1]
S = [0, 4, 0, -4, 0]
qlo, qhi = F(493,1000), F(4,5)


def support_bounds(t, L, half_cos, M, trunk):
    assert L**2 > 1+t**2 and half_cos**2 > (1-1/L)/2
    assert L*(1+half_cos)**2/4 < M
    v = [c-t*s for c,s in zip(C,S)]
    positive([trunk*sq - num for sq,num in zip(D2,v+[0]*4)], 0, 1)
    return [num + L*d for num,d in zip(v+[0]*4,D)]


def main():
    # The depth-three bound applies also to smaller depths by zero-angle padding.
    # For t=3/10, the depth-two cap uses the three-cosine bound.
    t, L, M = F(3,10), F(10441,10000), F(3425,10000)
    H = support_bounds(t, L, F(1454,10000), M, F(29,100))
    x = F(3,5)
    assert 4*x**3-3*x > -1/L and L*x**3 < F(29,100)
    U = (9-10*M)/17
    assert F(29,100) < U < M
    positive([2*U*sq-h for sq,h in zip(D2,H)], 0, qlo)
    positive([12*U*c-h for c,h in zip(C,H)], qlo, 1)
    assert 1/(1+qlo**2)**2 < F(13,20)

    t, L, M = F(1,5), F(10199,10000), F(308,1000)
    H = support_bounds(t, L, F(99,1000), M, M)
    V = (9-7*M)/20
    assert M < V
    positive([2*V*sq-h for sq,h in zip(D2,H)], qhi, 1)
    positive([2*V*d - F(37,100)*h for d,h in zip(D,H)], qlo, qhi)
    positive([2*V*s - F(3,20)*h for s,h in zip(S,H)], qlo, qhi)
    print('Tree 395: 493/1000<q<4/5, z7<-1/6, 37/100<norm(a7)<13/20, E.a7>3/20, E.a6>3/25.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    main()
