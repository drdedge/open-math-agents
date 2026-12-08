"""Verify a planar one-source capped realization of every remaining ten-face tree."""
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
CHAIN = [(3000, 0), (1948, 1415), (597, 1839), (-480, 1476), (-1000, 732), (-1000, 0)]

def tree_rows(parents, depth, points, strict):
    def dot(i, j):
        return sum(x*y for x,y in zip(points[i], points[j]))
    def compare(a, b):
        return a > b if strict else a >= b
    for i,k in enumerate(parents,1):
        assert compare(dot(i,k), dot(i,i))
        for j,d in enumerate(depth):
            if d < depth[i]-1:
                assert compare(dot(i,i), dot(i,j))
            if d == depth[i]-1 and j!=k:
                assert compare(dot(i,k), dot(i,j))

def strict_capped_hull(points):
    # Inside a cone of directions with fixed ordering, the optimal capped
    # projection is linear. Check both orientations of each boundary ray.
    assert len(points) == len(set(map(tuple, points))) == 10
    assert all(len(p)==2 and all(type(t) is int for t in p) for p in points)
    nonroot = points[1:]
    assert any((a[0]-c[0])*(b[1]-c[1]) != (a[1]-c[1])*(b[0]-c[0])
               for a,b,c in combinations(nonroot,3))
    for a,b in combinations(nonroot,2):
        for sign in (-1,1):
            u = (sign*(a[1]-b[1]), sign*(b[0]-a[0]))
            f = [sum(x*y for x,y in zip(p,u)) for p in points]
            x,y,z = sorted(f[1:])[:3]
            assert 10*x+10*y+7*z < -9*f[0]

def main():
    if not __debug__:
        raise RuntimeError('Enable assertions for certificate replay.')
    strict = {tuple(p):v for p,v in json.loads((HERE/'strict.json').read_text()).values()}
    trees = json.loads((ROOT/'remaining-ten.json').read_text())
    used = 0
    for parents in trees:
        assert len(parents)==9
        depth = [0]
        for i,k in enumerate(parents,1):
            assert type(k) is int and 0<=k<i
            depth.append(depth[k]+1)
        deep = [i for i,d in enumerate(depth) if d>=5]
        if len(deep)>=3:
            v = [CHAIN[min(d,5)] for d in depth]
            tree_rows(parents,depth,v,False)
            assert all(3*v[i][j] == -v[0][j] for i in deep[:3] for j in range(2))
        else:
            v = strict[tuple(parents)]
            assert v[0] == [10**8,0]
            tree_rows(parents,depth,v,True)
            strict_capped_hull(v)
            used += 1
    print(f'All {len(trees)} remaining trees pass the single-root capped test: {len(trees)-used} depth constructions, {used} strict planar configurations.')

if __name__=='__main__':main()
