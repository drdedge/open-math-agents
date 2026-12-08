"""Bound root and base projections on closed angle/norm boxes for pyramids."""
from fractions import Fraction as F
from functools import cache
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path[:0] = [str(ROOT/'eleven-face'), str(ROOT/'nine-weighted')]
from verify import trees, paths
from shape205 import cosine

Q = 2**20
HALF = 180*256


def upper(x):
    return -(-x.numerator*Q//x.denominator)


@cache
def power(depth, angle):
    hi = cosine(F(angle,256*depth))[1]
    return upper(max(hi,0)**depth)


@cache
def minus_cos(angle):
    return upper(-cosine(F(angle,256))[0])


def exclude(tree, b):
    path = list(paths(tree))
    distances = [len(p) for p in path]
    inside = [p[:len(path[b])] == path[b] for p in path]
    n = len(path)

    def visit(left, right, low, high):
        high = min(high,power(distances[b],left))
        if high<low:
            return True
        opposite = minus_cos(right)
        b_at_root = max(low*opposite,high*opposite)
        at_root = []
        at_base = [Q*opposite]
        for i in range(1,n):
            if i == b:
                continue
            if inside[i]:
                links = distances[i]-distances[b]+1
                at_root.append(high*power(links,HALF-right))
                at_base.append(high*power(links,HALF))
            else:
                links = distances[i]+1
                at_root.append(Q*power(links,HALF))
                at_base.append(Q*power(links,HALF-right))

        a1,a2 = sorted(at_root,reverse=True)[:2]
        if 500*b_at_root+537*a1+463*a2 < 500*Q**2:
            return True
        if sum(sorted(at_base,reverse=True)[:3]) < low*Q:
            return True
        if right-left<=2 and high-low<=64:
            return False
        if (right-left)*Q >= (high-low)*HALF and right-left>1:
            mid = (left+right)//2
            return visit(left,mid,low,high) and visit(mid,right,low,high)
        mid = (low+high)//2
        return visit(left,right,low,mid) and visit(left,right,mid,high)

    return visit(0,HALF,0,Q)


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    assert F(8,3)-F(179,500)>0 and (F(8,3)-F(179,500))**2 < F(16,3)
    recorded = json.loads((HERE/'placements.json').read_text())
    open_trees = json.loads((ROOT/'remaining-ten.json').read_text())
    catalogue = trees(10)
    for idx,bases in recorded.items():
        tree = catalogue[int(idx)]
        p = list(paths(tree))
        assert [p.index(x[:-1]) for x in p[1:]] in open_trees
        assert bases==sorted(set(bases)) and all(1<=b<=9 for b in bases)
        assert all(exclude(tree,b) for b in bases), (idx,bases)
    print('Verified',sum(map(len,recorded.values())),'excluded base placements among 46 ten-face trees.')


if __name__ == '__main__':
    main()
