"""Rational seven-facet polyhedra approaching the sharp source variation."""
from fractions import Fraction as F
from itertools import pairwise


def determinant(a, b, c):
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3])
               for i in range(3))


def vec(a, b):
    return tuple(x-y for x,y in zip(a,b))


def verify(epsilon):
    base = [(2,0,0), (-1,1,0), (-1,-1,0)]
    radius = F(3,4)+epsilon
    upper = [(x*radius, y*radius, F(1,4)) for x,y,_ in base]
    apex = (0,0,1)
    assert 4*(radius-1) > -radius/F(3,4)
    facets = [base[::-1]]
    for i,j in pairwise([0,1,2,0]):
        facets.append([base[i], base[j], upper[j], upper[i]])
    for i,j in pairwise([0,1,2,0]):
        facets.append([upper[i], upper[j], apex])
    vertices = base+upper+[apex]
    for a,b,c,*extra in facets:
        slacks = [determinant(vec(b,a),vec(c,a),vec(v,a)) for v in vertices]
        assert max(slacks) == 0 and slacks.count(0) == 3+len(extra)
    six_volume = F(0)
    first = [F(0)]*3
    for face in facets:
        for a,b in pairwise(face[1:]):
            d = determinant(face[0],a,b)
            assert d >= 0
            six_volume += d
            for k in range(3):
                first[k] += F(d,4)*(face[0][k]+a[k]+b[k])
    center = tuple(q/six_volume for q in first)
    assert center[:2] == (0,0) and 0 < center[2] < F(1,2)
    t = sum(determinant(*[vec(v,center) for v in face]) for face in facets[-3:])/six_volume
    variation_lower = t*(F(1,2)/center[2]-1)
    assert 0 < variation_lower < F(27,64)
    print(f'epsilon={epsilon}, selected excess mass {variation_lower}')
    return variation_lower


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    values = [verify(F(1,10**k)) for k in range(1,5)]
    assert values == sorted(values)
    assert values[-1] > F(4218,10000)
