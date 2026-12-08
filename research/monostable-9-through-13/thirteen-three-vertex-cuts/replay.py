"""Realize every three-vertex removal pattern and test one rational cutting plane per pattern."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'thirteen-oblique-cuts'))
# Load the vertex geometry module under a distinct name when run as a script.
import importlib.util
spec = importlib.util.spec_from_file_location('vertex_cuts',HERE.parent/'thirteen-oblique-cuts/replay.py')
vertex_cuts = importlib.util.module_from_spec(spec)
spec.loader.exec_module(vertex_cuts)
from exact import N, cross, det, dot
sub = vertex_cuts.sub


def cut_plane(vertices, adjacency, faces, path, normals, offsets, margin_scale):
    a, b, c = path
    face, = faces[a] & faces[b] & faces[c]
    normal = normals[face]
    midpoints = []
    for end in (a,c):
        other, = (j for j in adjacency[end] if j!=b and face in faces[j])
        midpoints.append(tuple((x+y)/2 for x,y in zip(vertices[end],vertices[other])))
    across = cross(normal,sub(*midpoints))
    height = dot(across,midpoints[0])
    if dot(across,vertices[b]) < height:
        across = tuple(-x for x in across)
        height = -height
    gaps = [dot(across,v)-height for v in vertices]
    on_face = [i for i in range(len(vertices)) if face in faces[i]]
    assert {i for i in on_face if gaps[i]>0} == set(path)
    margin = min(abs(gaps[i]) for i in on_face)
    assert margin>0
    tilt = max((gaps[i]+margin*margin_scale)/(offsets[face]-dot(normal,v))
               for i,v in enumerate(vertices) if face not in faces[i])
    plane = [x+tilt*y for x,y in zip(across,normal)] + [height+tilt*offsets[face]]
    scale = lcm(*(x.denominator for x in plane))
    coeff = [int(x*scale) for x in plane]
    common = gcd(*coeff)
    return tuple(x//common for x in coeff[:3]), coeff[-1]//common


def test_cut(vertices, adjacency, faces, path, normals, offsets, weight, first_moment, margin_scale=1, audit=False):
    n,h = cut_plane(vertices,adjacency,faces,path,normals,offsets,margin_scale)
    signed = [dot(n,v)-h for v in vertices]
    removed = set(path)
    assert {i for i,s in enumerate(signed) if s>0} == removed and 0 not in signed
    piece = {vertices[i]:faces[i] for i in path}
    for i in path:
        for j in adjacency[i]:
            if j in removed:
                continue
            t = signed[i]/(signed[i]-signed[j])
            v = tuple(x+t*(y-x) for x,y in zip(vertices[i],vertices[j]))
            assert 0<t<1 and dot(n,v)==h
            piece[v] = (faces[i]&faces[j]) | {len(normals)}
    assert len(piece)==8
    # Faces opposite the coning vertex account for all volume of the piece.
    apex = vertices[path[1]]
    rem = 0
    numerator = [4*x for x in first_moment]
    for face in set.union(*piece.values())-piece[apex]:
        poly = [v for v in piece if face in piece[v]]
        anchor = poly[0]
        edges = [(a,b) for a,b in combinations(poly[1:],2) if len(piece[a]&piece[b])==2]
        assert len(edges)==len(poly)-2
        for a,b in edges:
            w = abs(det(sub(anchor,apex),sub(a,apex),sub(b,apex)))
            assert w>0
            rem += w
            for j in range(3):
                numerator[j] -= w*(apex[j]+anchor[j]+a[j]+b[j])
    assert 0 < rem < weight
    center = [v/(4*(weight-rem)) for v in numerator]
    if audit:
        # Independently cone the retained solid from an interior point to its face barycenters.
        kept = {v:faces[i] for i,v in enumerate(vertices) if i not in removed}
        kept.update({v:f for v,f in piece.items() if len(normals) in f})
        assert len(kept)==22
        apex = tuple(sum(row)/len(kept) for row in zip(*kept))
        total = 0
        mass = [0,0,0]
        for face in range(13):
            poly = [v for v in kept if face in kept[v]]
            assert len(poly)>=3
            mid = tuple(sum(row)/len(poly) for row in zip(*poly))
            for a,b in combinations(poly,2):
                if len(kept[a]&kept[b])!=2:
                    continue
                w = abs(det(sub(mid,apex),sub(a,apex),sub(b,apex)))
                assert w>0
                total += w
                for j in range(3):
                    mass[j] += w*(apex[j]+mid[j]+a[j]+b[j])
        assert total==weight-rem and [x/(4*total) for x in mass]==center
    controls = [*normals,n]
    distances = [b-dot(a,center) for a,b in zip(controls,[*offsets,h])]
    assert min(distances)>0
    margins = [min(dot(a,a)*distances[j]-dot(a,b)*distances[i]
                   for j,b in enumerate(controls) if i!=j) for i,a in enumerate(controls)]
    return sum(m>0 for m in margins), min(map(abs,margins))==0


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    histogram = Counter()
    close_cases = []
    tilted = Counter()
    triangles = 0
    for deleted in combinations(range(14),2):
        normals = [n for i,n in enumerate(N) if i not in deleted]
        offsets = [dot(n,n) for n in normals]
        pts, weight, moment = vertex_cuts.geom(normals,offsets)
        vertices, faces = list(pts), list(pts.values())
        assert len(vertices)==20
        adjacency = [{j for j in range(20) if i!=j and len(faces[i]&faces[j])==2} for i in range(20)]
        assert all(len(c)==3 for c in adjacency)
        triangles += sum(sum(k in f for f in faces)==3 for k in range(12))
        audit_first = True
        for middle, neighbors in enumerate(adjacency):
            for first,last in combinations(sorted(neighbors),2):
                if last not in adjacency[first]:
                    path = (first,middle,last)
                    args = (vertices,adjacency,faces,path,normals,offsets,weight,moment)
                    result = test_cut(*args,audit=audit_first)
                    audit_first = False
                    histogram[result] += 1
                    if result==(2,False):
                        close_cases.append((deleted,path))
                        for scale in [Fraction(1,16),Fraction(1,4),4,16,64]:
                            trial = test_cut(*args,margin_scale=scale)
                            if trial==(1,False):
                                raise RuntimeError(f'Monostable candidate: {deleted}, {path}, {scale}')
                            tilted[trial] += 1
                    if result==(1,False):
                        raise RuntimeError(f'Monostable candidate: {deleted}, {(first,middle,last)}')
    assert sum(histogram.values()) == 91*60-3*triangles
    print('Triangular facets across all 91 controls:',triangles)
    print('Realizable sets of three strictly removed vertices:',sum(histogram.values()))
    for (stable,boundary),count in sorted(histogram.items()):
        print('Stable faces',stable,'boundary equilibrium',boundary,'controls',count)
    print('Bistable primary controls as (deleted planes, path):',close_cases)
    print('Exact additional tilts for the bistable primary controls:')
    for (stable,boundary),count in sorted(tilted.items()):
        print('Stable faces',stable,'boundary equilibrium',boundary,'controls',count)


if __name__=='__main__':
    main()
