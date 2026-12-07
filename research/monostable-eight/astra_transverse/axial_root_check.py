"""Exclude root directions close to the plane transverse to the least-variance axis."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt

from axial_paths_check import SCALE, angles, ceil, split_supports, transitions

TREES = ((-1,0,0,1,2,3,5,6),(-1,0,0,1,3,4,5,6),(-1,0,1,2,3,4,5,6))


def arm_triples(tree):
    def path(v):
        chain = [v]
        while tree[chain[-1]] >= 0:
            chain.append(tree[chain[-1]])
        return chain

    possible = set()
    for v in range(8):
        for w in range(v):
            a, b = path(v), path(w)
            c = next(t for t in a if t in b)
            possible.add((*sorted((a.index(c),b.index(c))),len(path(c))-1))
    return [triple for triple in possible if not any(
        all(i<=j for i,j in zip(triple,other)) for other in possible if other != triple)]


def verify(k, cuts, nodes, kernel, supports):
    limits = []
    for left, right in zip(nodes, nodes[1:]):
        square = (1+(k-1)*min(left[1],right[1])**2)*SCALE**2/9
        floor = isqrt(square.numerator // square.denominator)
        limits.append(floor + (floor**2 < square))

    def advance(row):
        active = [(i,v) for i,v in enumerate(row) if v]
        if not active:
            return [0]*len(row)
        result = []
        for weights, low in zip(kernel,limits):
            n = max(v*weights[i] for i,v in active)
            bound = (n+SCALE-1)//SCALE
            result.append(bound if bound>=low else 0)
        return result

    @lru_cache(None)
    def reach(s):
        b = [ceil(SCALE*s*c) for c,_ in nodes[:-1]]
        rows = [[z if z>=low else 0 for z, low in zip(b,limits)]]
        for _ in range(7):
            rows.append(advance(rows[-1]))
        return rows

    for tree,cut in zip(TREES,cuts):
        bad = [i for i,(l,r) in enumerate(zip(nodes,nodes[1:])) if r[0]<=cut and l[0]>=-cut]
        triples = arm_triples(tree)
        for small,large in supports:
            a,b = reach(small), reach(large)
            for x,y,z in triples:
                for m,n in {(x,y),(y,x)}:
                    row = [min(u,v) for u,v in zip(a[m],reversed(b[n]))]
                    for _ in range(z):
                        row = advance(row)
                    assert not any(row[i] for i in bad), (k,cut,small,m,n,z)
        print(f'At k >= {k}, height {max(max(t) for t in triples)} requires |u0.e1| > {cut}', flush=True)


if __name__ == '__main__':
    nodes = angles(128)
    kernel = transitions(nodes)
    supports = split_supports(32)
    verify(F(4),(F(1,3),F(2,5),F(1,2)),nodes,kernel,supports)
    verify(F(9,2),(F(1,2),F(1,2),F(3,5)),nodes,kernel,supports)
