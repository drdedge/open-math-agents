"""Verify the constants for the affine-regular eleven-gon obstruction."""
from fractions import Fraction as F

g = F(191, 200)
# pi < 22/7 and cos x >= 1-x²/2.
assert 1 - (F(22, 7)/11)**2/2 > g
# log cos x <= -x²/2, pi>3, exp(y)>1+y+y²/2.
def upper_cosine_product(n):
    y = F(9, 2*n)
    return 1/(1+y+y*y/2)

assert g-(1+g)/(1+4*g) > upper_cosine_product(7)
assert upper_cosine_product(12) < F(7, 10)
# cos(pi/8)^8 = ((2+sqrt(2))/4)^4.
assert F(99, 70)**2 > 2
assert 3*g*g*(1+4*g)/(4+g)**2 > ((2+F(99, 70))/4)**4
assert g*(1+g)>1
assert g*26>24
assert 25*(25-2)/(((25+1+g)/g)**2+1) > F(7, 10)
k = F(3, 5)
b = 3*(1+k+k**2+k**3)/(1+k+k**2-3*k**3)
# b=3+12/(k^(-3)+k^(-2)+k^(-1)-3) increases on (0,1).
assert b < 5
assert 18*(1-g)<1
# (t/b)' has numerator 4*(1+4k+k²)>0.
assert (1+2*k+3*k*k)/(3+2*k+k*k)>F(7, 10)
print('Verified all rational comparisons for affine-regular eleven-gon frusta.')
