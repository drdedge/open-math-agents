"""Combine exact exterior projection bounds with an interior subtree's depth bounds."""
from fractions import Fraction as F
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'eleven-pivot-tail'))
from replay import canonical, dual, gram

CASES = {1657: (4, [0,1,2,2,4,5,5,7,7,9])}
DEPTH = [F(-1), F(0), F(1,8), F(1,4), F(347,1000)]

def check(index):
    pivot, expected = CASES[index]
    parents = canonical(index)
    assert parents == expected
    paths = [[0]]
    for child, parent in enumerate(parents, 1):
        paths.append([*paths[parent], child])
    bounds = {}
    for i, path in enumerate(paths):
        if i == pivot:
            continue
        if pivot in path:
            d = len(path) - 1 - path.index(pivot)
            assert 1 <= d < len(DEPTH)
            bounds[i] = DEPTH[d]
        elif i == parents[pivot-1]:
            bounds[i] = F(-1)
    files = sorted(HERE.glob(f'shall-{index}-*.gz'))
    used = set()
    for f in files:
        proof = json.loads(gzip.decompress(f.read_bytes()))
        x, n, labels = proof['x'], proof['n'], proof['labels']
        assert proof['p'] == pivot
        assert type(x) is int and x not in bounds and x not in used and 0 <= x < 11
        assert type(n) is int and -100 <= n <= 100
        assert labels and labels[0] == 0 and len(set(labels)) == len(labels)
        assert all(type(i) is int and 0 <= i < 11 for i in labels)
        extra = [0]*gram.D
        extra[gram.col(pivot, x)], extra[gram.col(pivot, pivot)] = -100, -2*n
        blocks = dual(proof, parents, extra, labels)
        bounds[x] = F(n, 100)
        used.add(x)
        print(index, 'exterior', x, 'strict upper bound', bounds[x], 'PD blocks', blocks)
    assert used and set(bounds) == set(range(11)) - {pivot}
    top = sorted(bounds.values(), reverse=True)[:3]
    total = (10*top[0] + 10*top[1] + 7*top[2])/27
    assert total < F(1,3)
    print(index, 'opposite projection at pivot', pivot, '<=', total, '< 1/3')
    print(f'whole-tree exclusion {index}:', parents)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    for index in CASES:
        check(index)
