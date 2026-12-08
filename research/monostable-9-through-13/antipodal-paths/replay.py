"""Exact lower decimal bounds for the cap-area thresholds."""
from fractions import Fraction as F
from math import factorial, gcd, isqrt


def atan_inverse(q, terms):
    partial = sum(F((-1)**j, (2*j+1)*q**(2*j+1)) for j in range(terms))
    other = partial + F((-1)**terms, (2*terms+1)*q**(2*terms+1))
    return min(partial,other), max(partial,other)


def cosine_product(k):
    a,b = atan_inverse(5,16)
    c,d = atan_inverse(239,16)
    x = (16*a-4*d)/k
    y = (16*b-4*c)/k
    assert 0 < x <= y < 1
    def partial(value,count):
        return sum((-1)**i*value**(2*i)/factorial(2*i) for i in range(count))
    return partial(y,10)**k, partial(x,11)**k


def threshold(k, lower, upper):
    lo,hi = cosine_product(k)
    assert F(1,3) < lo <= hi < 1
    def square_root(q):
        scale = 10**18
        n = isqrt(q.numerator*scale*scale//q.denominator)
        return F(n,scale), F(n+1,scale)
    def poly(c,area,r):
        return (3*c-1)*area - 2*(1-c)*r - (3-c)
    # The polynomial has one positive root; it increases with c and decreases
    # with r at fixed area. Test both sides of the printed threshold enclosure.
    assert poly(hi,lower,square_root(lower)[0]) < 0
    assert poly(lo,upper,square_root(upper)[1]) > 0


def intersecting_caps():
    observed = {}
    for p in range(3,12):
        for q in range(p,12):
            if p+q-gcd(p,q) != 11:
                continue
            directions = {F(i,p) for i in range(p)} | {F(i,q) for i in range(q)}
            assert len(directions) == 11
            # Place the left endpoint just before the first contained direction.
            observed[p,q] = max(sum((x-start)%1 < F(1,2) for x in directions)
                                for start in directions)
    assert observed == {(5,7): 7, (11,11): 6}
    return observed


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    for k,start in [(11,42938697676),(10,51212540995),(8,88923953236),(7,145016571356)]:
        threshold(k,F(start,10**10),F(start+1,10**10))
        print(k,'edges, cap-area threshold between',F(start,10**10),'and',F(start+1,10**10))
    print('Intersecting equiangular caps and semicircle counts:', intersecting_caps())
    assert cosine_product(5)[1] < F(349,1000)
    assert F(3,4)**3 == F(27,64)
    print('Half-turn comparisons for five and six links verified.')
