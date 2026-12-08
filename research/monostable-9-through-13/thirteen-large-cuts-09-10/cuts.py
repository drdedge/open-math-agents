"""Classify complete cutting-plane chambers on deletion (9,10), sizes seven to ten."""
from collections import Counter
from pathlib import Path
from itertools import combinations
import json
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'thirteen-five-polarized-pilot'))
from five_cone import prep,certify,dot,sandwich
from all_patterns import patterns
from five_bounds import piece,volume
sys.path.insert(0,str(HERE.parent/'thirteen-five-all-controls'))
from nested import certify as nested_certify


def verify_moments(points, faces, adj, group, signs, W, M):
    """Compare removed-cap subtraction with a direct fan of the retained body."""
    vertices = list(points)
    edges, tetrahedra, _ = piece(faces,adj,group)
    tips = [tuple(a+(b-a)*signs[i]/(signs[i]-signs[j])
                  for a,b in zip(vertices[i],vertices[j])) for i,j in edges]
    local = [vertices[i] for i in group]+tips
    retained = {v:f for i,(v,f) in enumerate(points.items()) if i not in group}
    retained.update({v:(faces[i]&faces[j])|{12} for v,(i,j) in zip(tips,edges)})
    removed_weight = 0
    removed_moment = [0]*3
    for ids in tetrahedra:
        tet = [local[k] for k in ids]
        w = abs(volume(*tet))
        assert w>0
        removed_weight += w
        removed_moment = [m+w*sum(axis) for m,axis in zip(removed_moment,zip(*tet))]
    center = tuple(sum(axis)/len(retained) for axis in zip(*retained))
    weight = 0
    moment = [0]*3
    for f in range(13):
        polygon = [v for v,fs in retained.items() if f in fs]
        assert len(polygon)>=3
        middle = tuple(sum(axis)/len(polygon) for axis in zip(*polygon))
        for a,b in combinations(polygon,2):
            if len(retained[a]&retained[b])==2:
                tet = (center,middle,a,b)
                w = abs(volume(*tet))
                weight += w
                moment = [m+w*sum(axis) for m,axis in zip(moment,zip(*tet))]
    assert weight+removed_weight==W
    assert [a+b for a,b in zip(moment,removed_moment)]==[4*x for x in M]


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    generate = '--generate' in sys.argv
    pair = (9,10)
    expected = {7:98,8:76,9:46,10:14}
    base = prep(pair,1024,7)
    ns,faces,adj,_,_,_,_ = base
    points,W,M = sandwich.base.geom(ns,[dot(n,n) for n in ns])
    masks = patterns(list(points),faces)
    maximum = max(m.bit_count() for m in masks)
    hulls = sandwich.Hulls(list(points),faces,ns,W,M,maximum_removed=maximum)
    eligible = sorted(m for m in masks if m.bit_count() in expected)
    hit = set()
    for m in sorted(eligible,key=lambda m:(-m.bit_count(),m)):
        sub = [s for s in eligible if s&m==s and s not in hit]
        if sub and len(hulls.check(tuple(i for i in range(20) if m>>i&1)))>=2:
            hit.update(sub)
    hulls.reset()
    assert Counter(m.bit_count() for m in hit)=={7:26,8:23,9:14,10:4}
    for size,total in expected.items():
        group_masks = [m for m in eligible if m.bit_count()==size]
        assert len(group_masks)==total
        rough = base if size==7 else prep(pair,1024,size)
        fine = None
        result = []
        for mask in group_masks:
            rays = [r for r,(pos,neg) in rough[4].items() if not(pos & ~mask or neg & mask)]
            plane = tuple(map(sum,zip(*rays)))
            signs = [dot(plane,v) for v in rough[5]]
            assert all(signs) and all((g>0)==bool(mask>>i&1) for i,g in enumerate(signs))
            vertices = {i for i in range(20) if mask>>i&1}
            seen = {min(vertices)}
            for _ in vertices:
                seen |= {j for i in seen for j in adj[i] if j in vertices}
            assert seen==vertices
            verify_moments(points,faces,adj,tuple(sorted(vertices)),signs,W,M)
            if mask in hit:
                result.append([mask,1,0,0])
                continue
            ok,nodes,cells = certify(rough,mask,12,1600,True)
            stage = 2
            if not ok:
                fine = fine or prep(pair,65536,size)
                ok,nodes,cells = certify(fine,mask,28,20000,True)
                stage = 3
            if not ok:
                ok,nodes,cells = nested_certify(fine,mask,24,10000,True)
                stage = 4
            result.append([mask,stage if ok else 0,nodes,cells])
        dest = HERE/f'size-{size}.json'
        if generate:
            dest.write_text(json.dumps(result,separators=(',',':'))+'\n')
        else:
            assert result==json.loads(dest.read_text())
        print(size,dict(sorted(Counter(row[1] for row in result).items())),flush=True)


if __name__=='__main__':
    main()
