"""Verify the needle polynomial, the sharpness family and a separating flow."""
from fractions import Fraction as F
from itertools import pairwise
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
geom = runpy.run_path(str(HERE/'crease_sharpness.py'))
lib = runpy.run_path(str(HERE/'subset_masses.py'))


def needle(r):
    # q is normalized from (1-x+rx)^2. Compute the left-side absolute moment.
    a = r-1
    den = 1+a+a*a/3
    m = (F(1,2)+2*a/3+a*a/4)/den
    mad = 2*(m*m/2 + a*m**3/3 + a*a*m**4/12)/den
    remainder = ((r-1)**2*(r*r+2*r+3)*(3*r*r+2*r+1)
                 *(5*r**4+16*r**3+18*r*r+16*r+5))
    assert m*(1-m)-mad == remainder/(512*(r*r+r+1)**5)


def folded_prism(epsilon):
    ring = [(2,0), (-1,1), (-1,-1)]
    bottom = [(x,y,0) for x,y in ring]
    middle = [(x*(1+epsilon),y*(1+epsilon),F(1,2)) for x,y in ring]
    top = [(x,y,1) for x,y in ring]
    faces = [bottom[::-1], top]
    for low, high in ((bottom,middle), (middle,top)):
        for i,j in pairwise([0,1,2,0]):
            faces.append([low[i],low[j],high[j],high[i]])
    det, sub = geom['determinant'], geom['vec']
    vertices = bottom+middle+top
    center = (0,0,F(1,2))
    difference = six_volume = F(0)
    for face in faces:
        a,b,c = face[:3]
        sides = [det(sub(b,a),sub(c,a),sub(v,a)) for v in vertices]
        assert max(sides) == 0 and sides.count(0) == len(face)
        signed = F(0)
        for b,c in pairwise(face[1:]):
            weight = det(sub(a,center),sub(b,center),sub(c,center))
            assert weight > 0
            six_volume += weight
            # Upper source slack minus lower source slack, up to sign.
            signed += weight*(4*F(a[2]+b[2]+c[2],3)-2)
        difference += abs(signed)
    variation = difference/(2*six_volume)
    print(f'epsilon={epsilon}, cap-row total variation {variation}')
    return variation


def separated_flow():
    d = F(10,19)
    raw = [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),
           (d,d,0),(-d,d,0),(-d,-d,0),(d,-d,0),(0,0,1),(0,0,-1)]
    normals,H,centers,_ = lib['LIB']['geometry'](raw,condition=False)
    h = [v/3 for v in H]
    t = F(3,5)
    offsets = [t,t,-t,-t,0,0,0,0,0,0]
    changed = [(x,y,z+s) for (x,y,z),s in zip(centers,offsets)]
    lib['LIB']['check_flow'](normals,H,changed)
    rows = [lib['source_row'](a,changed,h) for a in normals]
    for row in rows:
        assert lib['check_subsets'](row,h) <= F(27,64)
    pair = sum(abs(a-b) for a,b in zip(rows[8],rows[9]))/2
    assert pair == F(415,597) > F(2,3)
    print(f'Perturbed prism passes all single-row subset bounds, cap pair {pair} > 2/3.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    # After clearing (r²+r+1)^5 the identity has degree at most 10.
    for i in range(11):
        needle(F(i))
    separated_flow()
    values = [folded_prism(F(1,10**k)) for k in range(1,5)]
    assert values == sorted(values) and F(6666,10000) < values[-1] < F(2,3)
