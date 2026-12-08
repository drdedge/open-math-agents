"""Rational polynomial bounds for the trunk and its predecessor in tree 395."""
from fractions import Fraction as F
from importlib.util import module_from_spec, spec_from_file_location
from math import comb
from pathlib import Path

peer = Path(__file__).resolve().parents[1] / 'ten-395-azimuth/replay.py'
spec = spec_from_file_location('azimuth_certificate', peer)
azimuth = module_from_spec(spec)
spec.loader.exec_module(azimuth)


def positive_between(coefficients, lo, hi):
    # Compose the original polynomial with lo+(hi-lo)x and verify on 0<=x<=1.
    transformed = [sum(c * comb(i, j) * lo**(i-j) * (hi-lo)**j
                       for i, c in enumerate(coefficients) if i >= j)
                   for j in range(len(coefficients))]
    azimuth.positive_on_unit_interval(transformed, 10)


def main():
    L = F(11181, 10000)
    assert L*L > F(5,4)
    # M3 = L_true (1+sqrt((1-1/L_true)/2))^2 / 4.
    half_cos = F(23,100)
    assert half_cos**2 > (1-1/L)/2
    assert L*(1+half_cos)**2/4 < F(423,1000)
    U = F(477,1700)
    assert F(553,2000) < U and (10*F(423,1000) + 17*U)/27 == F(1,3)
    D = [1,0,2,0,1,0,0,0,0]
    D2 = [1,0,4,0,6,0,4,0,1]
    N = [-1,-2,6,2,-1,0,0,0,0]
    C = [-1,0,6,0,-1]
    q0 = F(12,25)
    positive_between([2*U*s - n - L*d for s,n,d in zip(D2,N,D)], 0, q0)
    positive_between(C, q0, 1)
    positive_between([14*U*c - n - L*d for c,n,d in zip(C,N,D)], q0, 1)
    assert 1/(1+q0**2)**2 < F(2,3)
    print('Tree 395: a child has tilted support >477/1700; q>12/25, z7<-1/7, norm(a7)<2/3, E.a6>1/12.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    main()
