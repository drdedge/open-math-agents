"""Verify order-dependent bounds on leaf separation and inertia anisotropy."""
from fractions import Fraction as F
from functools import cache
from pathlib import Path
import json
import sys

here = Path(__file__).resolve().parent
top = here.parent
sys.path.insert(0, str(top / "ten-physical-roots" / "model"))
import edge_prefix
import primitives as P
from rules import combine, paths
sys.path.insert(0, str(top / "ten-physical-roots" / "ten-ranked"))
import rank
from geometry import geometry
sys.path.insert(0, str(top / "rotational-rings"))
from strips_driver import bounds

def model(tree, order, distance):
    rank.base = cache(lambda p: rank.forms(p, -1) + geometry(p))
    rows = rank.rows(tree, [((1,) + (0,) * 9, order)])
    depth = [len(path)-1 for path in paths(tree)]
    root = P.unit[0]
    for i in range(10):
        for j in range(i):
            a,b = (i,j) if depth[i] > depth[j] else (j,i)
            if depth[a] > depth[b]:
                rows.append(combine((1,P.sym(root,P.unit[b])), (-1,P.sym(root,P.unit[a]))))
    diff = P.linear((1,P.unit[8]), (-1,P.unit[9]))
    rows.append(combine((1000,P.sym(diff,diff)), (-distance,P.sym(root,root))))
    return rows

def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    tree = edge_prefix.trees[431]
    assert tree == (0,1,2,3,0,5,6,7,7)
    cap = F(34657,100000)
    assert F(bounds(144)[1],10**6)**5 < cap
    weight_cap = F(10,27)
    gap = F(1,12)-2*weight_cap*(cap-F(1,4))
    assert gap > 0
    group_mass = weight_cap + gap/(cap-F(1,4))
    delta = 1+1/cap
    threshold = 16/(9*delta)
    assert threshold*gap/(weight_cap*(cap-F(1,4))+gap)**2 > 1/(6*cap)
    separation = F(4,3)-threshold/group_mass
    assert separation > 0
    covariance = F(12,5)*separation**2
    assert covariance > F(3925,10000)
    print("Root-source wall mass on facets 8 and 9 exceeds",group_mass)
    print("Covariance squared length of their difference exceeds",covariance)
    db=json.loads((here/"diff-duals.json").read_text())
    for key,bound,claim in [("489",45,F(1453,100)),("849",36,F(1817,100)),("894",28,F(2336,100))]:
        order=tuple(map(int,key))
        assert rank.verify(model(tree,order,bound),db[key])
        assert covariance > F(3,5)*claim*bound/1000
        print(f"{key}: Euclidean squared length < {bound}/1000; covariance condition number > {claim}.")
if __name__ == "__main__":
    main()
