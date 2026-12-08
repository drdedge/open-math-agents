"""Rational checks of the common mass bound on three facet-source rows."""
import json
import runpy
from fractions import Fraction as F
from itertools import combinations, pairwise
from pathlib import Path

HERE = Path(__file__).resolve().parent
geom = runpy.run_path(str(HERE/'crease_sharpness.py'))
source = runpy.run_path(str(HERE/'subset_masses.py'))


def roof(epsilon):
    tri = [(0,0), (3,0), (0,3)]
    lower = [(x,y,-1) for x,y in tri]
    upper = [(x,y,1) for x,y in tri]
    top = (1,1,1+epsilon)
    bottom = (1,1,-1-epsilon)
    faces = []
    for i,j in pairwise([0,1,2,0]):
        faces.extend(([lower[i],lower[j],upper[j],upper[i]],
                      [upper[i],upper[j],top], [lower[j],lower[i],bottom]))
    center = (1,1,0)
    pts = lower+upper+[bottom,top]
    det, sub = geom['determinant'], geom['vec']
    weight = F(0)
    mean = [F(0)]*3
    shared = F(0)
    for face in faces:
        a,b,c = face[:3]
        signs = [det(sub(b,a),sub(c,a),sub(v,a)) for v in pts]
        assert max(signs) == 0 and signs.count(0) == len(face)
        rows = [F(0)]*3
        for b,c in pairwise(face[1:]):
            vol = det(sub(a,center), sub(b,center), sub(c,center))
            assert vol > 0
            weight += vol
            for j in range(3):
                mean[j] += vol*F(a[j]+b[j]+c[j]+center[j],4)
            x,y = (F(a[j]+b[j]+c[j],3) for j in range(2))
            for j,f in enumerate((x,y,3-x-y)):
                rows[j] += vol*f
        shared += min(rows)
    assert tuple(x/weight for x in mean) == center
    assert shared/weight == (1+epsilon)/(3*(3+epsilon))
    assert shared/weight > F(1,9)
    return shared/weight


def controls():
    families = [('ten-affine-controls',[324,341,707,712,713,715,716,717,718],'inputs'),
                ('ten-affine-seven',[545,546,547],'inputs'),
                ('ten-conditioned',[545,546,547],'controls')]
    count = 0
    smallest = F(1)
    for folder, ids, subdir in families:
        for label in ids:
            path = HERE.parent/folder/subdir/f'{label}.json'
            _, raw = json.loads(path.read_text())
            normals,H,centers,_ = source['LIB']['geometry'](raw)
            h = [v/3 for v in H]
            rows = [source['source_row'](a,centers,h) for a in normals]
            for triple in combinations(rows,3):
                mass = sum(min(column) for column in zip(*triple))
                assert mass >= F(1,9)
                smallest = min(mass,smallest)
                count += 1
    print(f'{count} source triples checked on fifteen ten-face controls.')
    assert smallest > F(1,9)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    controls()
    results = [roof(F(1,10**i)) for i in range(1,5)]
    assert results == sorted(results,reverse=True)
    print('Nine-facet example at epsilon=1/10000:', results[-1])
