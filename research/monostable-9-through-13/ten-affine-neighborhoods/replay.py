"""Certify perturbation radii for affine stability of homogeneous ten-face solids."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations
import json
import lzma
from pathlib import Path
import sys

CONTROLS = Path(__file__).resolve().parent.parent / "ten-affine-controls"
sys.path.insert(0, str(CONTROLS))
from proof_core import balanced, bil, cross, det, det_int, dot

GRID = 1 << 128

def difference(a, b):
    return tuple(x-y for x, y in zip(a,b))

def blockers(points, i, j):
    return bil(points[i], difference(points[j], points[i]))

def row_for(points, key):
    if key.startswith("d"):
        d = tuple(map(int, key[1:].split(",")))
        assert len(d) == 3 and any(d)
        return bil(d,d)
    i,j = map(int, key[1:].split("-"))
    if key[0] == "b":
        return blockers(points, i, j)
    assert key[0] == "o"
    return difference(bil(points[j], points[j]), bil(points[i], points[i]))

def branch_circuits(data, adjacency):
    """Verify every leaf is licensed by the assumed blockers or positivity."""
    leaves = set()
    def visit(root, chosen, node):
        if isinstance(node, list):
            assert len(node) == len(set(node)) == 7
            assert all(key[0] == "d" or
                       (key[0] in "bo" and "b"+key[1:] in chosen) for key in node)
            leaves.add(tuple(sorted(node)))
        elif "cycle" in node:
            c = node["cycle"]
            assert len(set(c)) == len(c) >= 2
            assert all(f"b{i}-{j}" in chosen for i,j in zip(c, c[1:]+c[:1]))
        else:
            i = node["face"]
            assert 0 <= i < len(adjacency) and i != root
            neighbors = sorted(adjacency[i])
            assert len(neighbors) == len(node["children"])
            for j,child in zip(neighbors, node["children"]):
                visit(root, chosen | {f"b{i}-{j}"}, child)
    ids = list(range(len(adjacency)))
    assert data["ids"] == ids and sorted(map(int,data["roots"])) == ids
    for label,tree in data["roots"].items():
        visit(int(label), set(), tree)
    return leaves

def circuit_margin(points, leaves):
    rows = {}
    scales = []
    for key in set().union(*leaves):
        row = row_for(points,key)
        scale = max(map(abs,row))
        assert scale > 0
        rows[key] = tuple(int(F(z)*GRID/scale) for z in row)
        if key[0] != "d":
            scales.append(scale)

    @cache
    def minor(keys):
        return det_int([rows[key] for key in keys])

    smallest = GRID**6 * 720
    for leaf in sorted(leaves):
        cof = [(-1)**i * minor(leaf[:i]+leaf[i+1:]) for i in range(7)]
        assert min(cof)>0 or max(cof)<0, leaf
        smallest = min(smallest, *map(abs,cof))
    return F(smallest,GRID**6), min(scales)

def outer_radius(points):
    vertices = []
    for a,b,c in combinations(points,3):
        z = det(a,b,c)
        if not z:
            continue
        x = tuple(sum(v)/z for v in zip(cross(b,c),cross(c,a),cross(a,b)))
        if all(dot(p,x)<=1 for p in points):
            vertices.append(x)
    assert vertices
    return max(sum(map(abs,x)) for x in vertices)

def certify(folder, name, trial):
    _,coordinates = json.loads((folder/'inputs'/f'{name}.json').read_text())
    ns,hs,adj = balanced(coordinates)
    points = [tuple(F(x)/h for x in n) for n,h in zip(ns,hs)]
    scale = max(abs(x) for row in points for x in row)
    points = [tuple(x/scale for x in row) for row in points]
    data = json.loads(lzma.decompress((folder/'proofs'/f'{name}.xz').read_bytes()))
    leaves = branch_circuits(data,adj)
    margin, row_scale = circuit_margin(points,leaves)
    orientation = min(abs(det(difference(a,d),difference(b,d),difference(c,d)))
                      for a,b,c,d in combinations(points,4))
    assert orientation>0 and 7000*F(1,GRID)<margin

    # Reuse a nonsingular rational affine transform attaining two stable faces.
    L = trial['metric_factor']
    assert det(*L)
    G = [[dot(a,b) for b in L] for a in L]
    g = [G[0][0],G[1][1],G[2][2],G[1][2],G[0][2],G[0][1]]
    gaps = [max(dot(g,blockers(points,i,j)) for j in range(len(points)) if i!=j)
            for i in range(len(points))]
    stable = [i for i,z in enumerate(gaps) if z<0]
    assert stable == trial['stable'] and len(stable)==2 and all(gaps)
    centered_radius = F(1,2)
    while True:
        e = 8*centered_radius + 4*centered_radius**2
        eta = F(1,GRID) + e/row_scale
        if (eta <= F(1,10) and 7000*eta < margin and 336*centered_radius < orientation
            and e*sum(map(abs,g)) < min(map(abs,gaps))):
            break
        centered_radius /= 2

    R = outer_radius(points)
    raw_radius = centered_radius
    while True:
        if raw_radius*R < 1:
            t = 1/(1+raw_radius*R)
            s = 1/(1-raw_radius*R)
            center_bound = s*R*((s/t)**3-1)
            shift = (1+raw_radius)*center_bound
            if shift < 1 and (raw_radius+shift)/(1-shift) <= centered_radius:
                break
        raw_radius /= 2
    print(f"{name}  {len(leaves):4d} circuits  centered {centered_radius}  raw {raw_radius}  stable {stable}", flush=True)

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    for folder in (CONTROLS, CONTROLS.parent / "ten-affine-seven"):
        trials = json.loads((folder/'trials.json').read_text())
        for trial in trials:
            certify(folder,trial['id'],trial)
