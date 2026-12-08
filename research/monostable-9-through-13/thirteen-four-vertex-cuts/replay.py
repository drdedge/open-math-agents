"""Enumerate separable four-vertex cuts using exact extreme rays of plane space."""
from collections import Counter
from itertools import combinations
from math import gcd,lcm
from pathlib import Path
import importlib.util
import sys

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location('vertex_cuts',ROOT/'thirteen-oblique-cuts/replay.py')
base = importlib.util.module_from_spec(spec)
spec.loader.exec_module(base)
dot,det,sub = base.dot,base.det,base.sub
ALL = (1<<20)-1


def plane_rays(vertices, removed_count=4):
    # Integer homogeneous vertex coordinates have positive last component.
    pts=[]
    for v in vertices:
        den=lcm(*(x.denominator for x in v))
        pts.append(tuple(int(x*den) for x in v)+(den,))
    rays={}
    for a,b,c in combinations(pts,3):
        rows=tuple(zip(a,b,c))
        ray=tuple(((-1)**j)*det(*(rows[:j]+rows[j+1:])) for j in range(4))
        g=gcd(*ray)
        if not g:
            continue
        ray=tuple(x//g for x in ray)
        for sign in (-1,1):
            k=tuple(x*sign for x in ray)
            if k in rays:continue
            values=[dot(k,v) for v in pts]
            pos=sum(1<<i for i,x in enumerate(values) if x>0)
            neg=sum(1<<i for i,x in enumerate(values) if x<0)
            if removed_count is None or (pos.bit_count()<=removed_count and neg.bit_count()<=20-removed_count):
                rays[k]=(pos,neg)
    return rays


def pattern_planes(vertices,adjacent,faces):
    choices={}
    facets=[{i for i,f in enumerate(faces) if j in f} for j in range(12)]
    for group in combinations(range(20),4):
        cut=set(group)
        if any(f<=cut for f in facets):
            continue
        reached={group[0]}
        for _ in range(3):
            reached |= set.union(*(adjacent[i] for i in reached)) & cut
        if reached==cut:
            choices[sum(1<<i for i in group)]=[]
    # Exchange strict and boundary labels only inside this ray's zero set.
    for k,(pos,neg) in plane_rays(vertices).items():
        zero=ALL ^ (pos|neg)
        for subset in combinations((i for i in range(20) if zero & (1<<i)),4-pos.bit_count()):
            mask=pos|sum(1<<i for i in subset)
            if mask in choices:
                choices[mask].append((zero,k))
    unrealizable=0
    for mask,options in choices.items():
        needed=ALL
        plane=[0]*4
        for zero,ray in sorted(options,key=lambda o:(o[0].bit_count(),o[1])):
            if needed & ~zero:
                # Positive multipliers keep every already strict inequality strict.
                scale=1 << max(0,60-max(abs(x).bit_length() for x in ray))
                plane=[x+scale*y for x,y in zip(plane,ray)]
                needed &= zero
            if not needed:break
        if needed:
            unrealizable+=1
            continue
        yield tuple(i for i in range(20) if mask & (1<<i)),tuple(plane[:3]),-plane[3]
    yield None, len(choices), unrealizable


def stable_count(vertices,adj,faces,removed,n,h,normals,offsets,weight,first_moment):
    vals=[dot(n,v)-h for v in vertices]
    removed=set(removed)
    assert 0 not in vals and {i for i,x in enumerate(vals) if x>0}==removed
    cut={vertices[i]:faces[i] for i in removed}
    for i in removed:
        for j in adj[i]-removed:
            q=vals[i]/(vals[i]-vals[j])
            pt=tuple(a+q*(b-a) for a,b in zip(vertices[i],vertices[j]))
            cut[pt]=(faces[i]&faces[j])|{12}
    apex=vertices[min(removed)]
    rem=0
    moment=[4*x for x in first_moment]
    for face in set.union(*cut.values())-cut[apex]:
        poly=[v for v in cut if face in cut[v]]
        a=poly[0]
        edges=[(u,v) for u,v in combinations(poly[1:],2) if len(cut[u]&cut[v])==2]
        assert len(edges)==len(poly)-2
        for u,v in edges:
            w=abs(det(sub(a,apex),sub(u,apex),sub(v,apex)))
            assert w>0
            rem+=w
            for k in range(3):
                moment[k]-=w*(apex[k]+a[k]+u[k]+v[k])
    assert 0<rem<weight
    center=[x/(4*(weight-rem)) for x in moment]
    ns=[*normals,n]
    hs=[b-dot(a,center) for a,b in zip(ns,[*offsets,h])]
    assert min(hs)>0
    margin=[min(dot(a,a)*hs[j]-dot(a,b)*hs[i] for j,b in enumerate(ns) if i!=j)
            for i,a in enumerate(ns)]
    return sum(x>0 for x in margin), 0 in margin


def main():
    if not __debug__:raise RuntimeError('Enable assertions.')
    summary=Counter()
    for deleted in combinations(range(14),2):
        ns=[a for i,a in enumerate(base.N) if i not in deleted]
        hs=[dot(a,a) for a in ns]
        pts,weight,moment=base.geom(ns,hs)
        vs,faces=list(pts),list(pts.values())
        assert len(vs)==20
        adj=[{j for j in range(20) if i!=j and len(f&faces[j])==2} for i,f in enumerate(faces)]
        counts=Counter()
        for group,n,h in pattern_planes(vs,adj,faces):
            if group is None:
                assert sum(counts.values())==n-h
                print(deleted,'eligible',n,'inseparable',h,'controls',sorted(counts.items()),flush=True)
                summary['eligible']+=n
                summary['inseparable']+=h
                break
            count,boundary=stable_count(vs,adj,faces,group,n,h,ns,hs,weight,moment)
            if count<=1 or boundary:
                print('inspect',deleted,group,n,h,count,boundary,flush=True)
            counts[count,boundary]+=1
            summary[count,boundary]+=1
    assert (summary['eligible'], summary['inseparable']) == (9492,2203)
    assert sum(n for k,n in summary.items() if isinstance(k,tuple) and k[0]>=2 and not k[1]) == 7289
    print('totals',sorted(summary.items(),key=str))


if __name__=='__main__':
    main()
