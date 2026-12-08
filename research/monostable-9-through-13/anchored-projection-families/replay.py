"""Bound capped opposite-source means on a finite sequence of anchor inclinations."""
from fractions import Fraction as F
from functools import cache
from math import ceil
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path[:0] = [str(ROOT/'eleven-face'), str(ROOT/'nine-weighted')]
from verify import trees
from shape205 import cosine

SCALE = 100000
ANGLES = (0,3,6,9,12,15,18,21,24,25,26,27,28,30,32,34,36)


def paths(tree):
    result = []
    def visit(node, parent_path):
        path = parent_path + (len(result),)
        result.append(path)
        for child in node:
            visit(child, path)
    visit(tree, ())
    return result


@cache
def sec(alpha):
    return 1 / cosine(alpha)[0]


@cache
def cos_power(angle, steps):
    return max(0, cosine(F(angle, steps))[1])**steps


@cache
def bound(kind, dist, h, depth, lo, hi, alpha):
    if kind == 'exterior':
        # The pivot is the unique child of the normalized root.
        tan = sec(alpha)*cosine(90-alpha)[1]
        upper = -1 + 3*tan*cos_power(90, depth+1)
    elif kind == 'anchor':
        turn = 180-max(abs(lo-alpha), abs(hi-alpha))
        upper = sec(alpha)*cos_power(lo,h)*cos_power(turn,dist+1)
    else:
        assert kind == 'other'
        upper = sec(alpha)*cos_power(180-alpha,dist+1)
    return ceil(SCALE*upper)


def signature(ps, p, c):
    h = len(ps[c])-len(ps[p])
    depth = max(map(len,ps))-len(ps[p])
    items = []
    for i,path in enumerate(ps):
        if i == p:
            continue
        if p not in path:
            assert p == 1 and i == 0
            items.append(('exterior',0))
        elif c in path:
            items.append(('anchor',len(path)-len(ps[c])))
        else:
            items.append(('other',len(path)-len(ps[p])))
    return h, depth, tuple(sorted(items))


@cache
def covers(sig):
    h,depth,items = sig
    last = min(180,90*h)
    for lo in range(0,last,3):
        hi = min(lo+3,last)
        for alpha in ANGLES:
            vals = sorted((bound(kind,d,h,depth,lo,hi,alpha) for kind,d in items),
                          reverse=True)
            if 10*vals[0]+10*vals[1]+7*vals[2] < 9*SCALE:
                break
        else:
            return False
    return True


def constants():
    def atan(q):
        s = sum(F((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(8))
        return s,s+F(1,17*q**17)
    al,au = atan(5)
    bl,bu = atan(239)
    assert F(314159265,10**8) < 16*al-4*bu <= 16*au-4*bl < F(314159266,10**8)
    a = 26
    assert cos_power(90,6) < F(5,6)
    assert -1 + 3*sec(a)*cosine(90-a)[1]*cos_power(90,6) < F(272,1000)
    assert sec(a)*cos_power(180-a,3) < F(272,1000)
    assert sec(a)*cos_power(180+a,5) < F(272,1000)
    assert sec(a)*cos_power(180+a,6) < F(353,1000)
    assert F(20*353+7*272,27000) < F(1,3)


def verify_all():
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    constants()
    records = json.loads((HERE/'anchors.json').read_text())
    found = {}
    for n in (10,11,12,13):
        forest = trees(n)
        found[n] = set()
        for key,(p,c) in records[str(n)].items():
            i = int(key)
            assert str(i)==key and 0 <= i < len(forest)
            t = forest[i]
            assert p == 0 or (p == 1 and len(t)==1)
            ps = paths(t)
            assert type(c) is int and 0 <= c < n and p != c and p in ps[c]
            ds = [len(path)-len(ps[p]) for path in ps if p in path]
            closed_form = (max(ds)==5 and ds.count(3)==1 and ds.count(5)<=2
                           and len(ps[c])-len(ps[p])==3)
            assert closed_form or covers(signature(ps,p,c)), (n,i,p,c)
            found[n].add(i)
        print(n,'faces, verified catalogue entries',len(found[n]))
    return found


if __name__ == '__main__':
    verify_all()
