"""Exact pivot projection and tilted tail certificates on eleven normals."""
import gzip
import json
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path[:0] = [str(ROOT / 'eleven-source-witnesses'), str(ROOT / 'eleven-face'),
                str(ROOT / 'nine-weighted')]
from verify import trees
import verify_cap as gram
from shape205 import cosine


def canonical(index):
    result = []
    def visit(tree, parent):
        for child in tree:
            result.append(parent)
            visit(child, len(result))
    forest = trees(11)
    assert len(forest) == 1842
    visit(forest[index], 0)
    return result


def dual(proof, tree, extra, labels):
    assert proof['parents'] == tree and proof['omit'] is True
    assert proof['labels'] == labels
    blocks, equations = gram.equalities(labels)
    forms = gram.forms(tree, -1) + [extra]
    assert len(proof['weights']) == blocks and len(proof['equal']) == len(equations)
    matrices = []
    for weights in proof['weights']:
        assert len(weights) == len(forms) and all(type(w) is int and w >= 0 for w in weights)
        matrices.append([-2 * sum(w*f[t] for w, f in zip(weights, forms))
                         for t in range(gram.D)])
    for w, equation in zip(proof['equal'], equations):
        assert type(w) is int
        for j, c in equation.items():
            b, t = divmod(j, gram.D)
            i, k = gram.pairs[t]
            matrices[b][t] -= (1 + (i == k)) * w * c
    assert all(map(gram.definite, matrices))
    return blocks


def tail():
    # All angles passed to cosine are in degrees. Check the rational pi
    # enclosure used in its outward Taylor bounds via Machin's formula.
    def atan(q):
        s = sum(F((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(8))
        return s, s+F(1, 17*q**17)
    al, au = atan(5)
    bl, bu = atan(239)
    assert F(314159265, 10**8) < 16*al-4*bu <= 16*au-4*bl < F(314159266, 10**8)

    alpha = F(6)
    c, s = cosine(alpha), cosine(90-alpha)
    sec = 1/c[0]
    tan_lo, tan_hi = s[0]/c[1], s[1]/c[0]
    assert tan_hi < F(11,100)
    shallow = F(283, 1000)
    assert sec*cosine((180-alpha)/4)[1]**4 < shallow

    # With X02 > 12/25, t=cos(angle(root,pivot)) >= sqrt(12/25).
    # t(sec-t) decreases on this range, and t sqrt(1-t²) <= 1/2.
    t0 = F(6928, 10000)
    assert t0*t0 < F(12, 25) and 2*t0 > sec
    assert (t0*(sec-t0)+tan_hi/2) / (2*F(12, 25)) < shallow

    upper = F(0)
    for j in range(1800):
        lo, hi = F(j, 10), F(j+1, 10)
        sin_lo = min(cosine(abs(90-lo))[0], cosine(abs(90-hi))[0])
        f = -cosine(hi)[0] - tan_lo*sin_lo
        norm = cosine(lo/4)[1]**4
        one = norm*max(0, f, (f+sec)/2)
        two = norm*max(0, (3*f+sec)/2)
        upper = max(upper, shallow, (10*one+17*shallow)/27, (10*two+7*shallow)/27)
    assert upper < F(1, 3)
    return upper


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    tree = canonical(593)
    assert tree == [0,0,2,3,4,2,6,7,8,9]
    proof = json.loads(gzip.decompress((HERE / 'cut-593.json.gz').read_bytes()))
    assert [proof['q'], proof['num'], proof['den']] == [2, 48, 100]
    extra = [0]*gram.D
    extra[gram.col(0,0)], extra[gram.col(0,2)] = 96, -100
    print('593: X02 <= 12 X00 / 25 excluded by', dual(proof, tree, extra, [0]), 'integer PD blocks.')
    bound = tail()
    print('Tilted opposite-source upper bound:', bound, '< 1/3.')
    print('whole-tree exclusion 593:', tree)

    tree = canonical(1716)
    assert tree == [0,1,2,3,4,2,6,7,8,9]
    for x, labels in [(0, [0,1,2]), (1, [0])]:
        proof = json.loads(gzip.decompress((HERE / f'cut-1716-{x}.json.gz').read_bytes()))
        assert [proof['p'], proof['x']] == [2, x]
        extra = [0]*gram.D
        extra[gram.col(2,x)] = -200
        extra[gram.col(2,2)] = -90
        extra[gram.col(x,x)] = 22
        blocks = dual(proof, tree, extra, labels)
        print('1716: outside label', x, 'excluded as a tilted support by', blocks, 'integer PD blocks.')
    print('whole-tree exclusion 1716:', tree)


if __name__ == '__main__':
    main()
