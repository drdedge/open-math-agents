"""Exact interval certificate for arbitrary homothetic frusta with n<=15."""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial


@lru_cache(None)
def cos_upper(x):
    # Through x^16. The tail alternates with decreasing magnitudes for 0<=x<=22/7.
    return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(9))


def cos_lower(x):
    return cos_upper(x)-x**18/factorial(18)


def small_over_large(k):
    return (1+2*k+3*k*k)/(3+2*k+k*k)


def three_over_b(k):
    return (1+k+k*k-3*k**3)/(1+k+k*k+k**3)


@lru_cache(None)
def angle_bounds(low, high):
    # Only physical angles pi/2 <= theta <= pi are relevant.
    z_low = max(0, -cos_upper(low))
    z_high = 1 if high >= F(314, 100) else -cos_lower(high)
    upper = z_high*cos_upper(low/15)**15
    return z_low, upper


def certificate(angle_low, angle_high, k_low, k_high, depth=0):
    z_low, upper = angle_bounds(angle_low, angle_high)
    lower = max(small_over_large(k_low), (three_over_b(k_high)+z_low*z_low)/2)
    if lower > upper:
        return 1, depth
    assert depth < 16
    if depth % 2 == 0:
        mid = (angle_low+angle_high)/2
        children = [(angle_low, mid, k_low, k_high), (mid, angle_high, k_low, k_high)]
    else:
        mid = (k_low+k_high)/2
        children = [(angle_low, angle_high, k_low, mid), (angle_low, angle_high, mid, k_high)]
    results = [certificate(*child, depth+1) for child in children]
    return sum(count for count, _ in results), max(d for _, d in results)


if __name__ == '__main__':
    k = F(21, 40)
    assert F(26, 15)**2 > 3
    assert small_over_large(k) > ((2+F(26, 15))/4)**6
    assert three_over_b(k) > F(7, 10)
    assert 2*F(9, 20)-F(9, 20)**2 < F(7, 10)
    assert 1-2+F(2, 3)-F(4, 45) > -F(9, 20)
    assert 1+F(4, 11)+F(4, 11)**2/2 > F(10, 7)
    count, depth = certificate(F(3, 2), F(22, 7), F(0), F(1))
    print(f'All {count} rational rectangles excluded, maximum depth {depth}; n<=15.')
