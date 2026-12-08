"""Replay affine blocker trees for the exact compact ten-vertex cut."""
import sys
from math import gcd,lcm
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
RESEARCH=HERE.parent
sys.path.insert(0,str(RESEARCH/'thirteen-five-polarized-pilot'))
from five_cone import sandwich,dot
sys.path.insert(0,str(RESEARCH/'twelve-affine'))
import certify as metric


def geometry():
    ns=[n for i,n in enumerate(sandwich.base.N) if i not in (0,2)]
    hs=[dot(n,n) for n in ns]
    points,_,_=sandwich.base.geom(ns,hs)
    gaps=[dot((-1,-22,-20),p)-2888 for p in points]
    assert len(gaps)==20 and all(gaps) and sum(1<<i for i,g in enumerate(gaps) if g>0)==62138
    ns.append((-1,-22,-20));hs.append(2888)
    points,W,M=sandwich.base.geom(ns,hs)
    assert len(points)==22 and len(ns)==13
    adj=[set() for n in ns]
    for f in range(len(ns)):
        for j in range(f):
            if sum(f in face and j in face for face in points.values())>=2:
                adj[f].add(j);adj[j].add(f)
    heights=[h*W-dot(n,M) for n,h in zip(ns,hs)]
    den=lcm(*(v.denominator for v in heights))
    nums=[int(v*den) for v in heights]
    g=gcd(*nums)
    nums=[v//g for v in nums]
    assert min(nums)>0
    margins=[min(dot(n,n)*nums[j]-dot(n,other)*nums[i] for j,other in enumerate(ns) if j!=i)
             for i,n in enumerate(ns)]
    assert [i for i,v in enumerate(margins) if v>0]==[8,12] and 0 not in margins
    return ns,nums,adj


def main():
    if not __debug__:raise RuntimeError('Assertions required.')
    import json,lzma
    from itertools import combinations
    data=json.loads(lzma.decompress((HERE/'affine.json.xz').read_bytes()))
    assert data['ids']==list(range(13))
    body=geometry()
    keys=metric.verify(data,body)
    assert keys==set(range(13))
    rows,_,_=metric.rows_for(data['ids'],body)
    leaves=set()
    def walk(n):
        if isinstance(n,list):leaves.add(tuple(n))
        elif 'children' in n:
            for x in n['children']:walk(x)
    for node in data['roots'].values():walk(node)
    weak=[]
    for leaf in leaves:
        for key in leaf:
            if key.startswith('d') and key not in rows:
                d=tuple(map(int,key[1:].split(',')))
                rows[key]=metric.primitive(metric.bil(d,d))
        a=[rows[k] for k in leaf];m=len(a)
        for cols in combinations(range(6),m-1):
            matrix=[[r[k] for k in cols] for r in a]
            co=[(-1)**i*metric.det_int(matrix[:i]+matrix[i+1:]) for i in range(m)]
            if not any(co):continue
            assert (min(co)>=0 or max(co)<=0) and all(dot(co,col)==0 for col in zip(*a))
            if not any(c and k[0]!='b' for c,k in zip(co,leaf)):weak.append(leaf)
            break
        else:raise AssertionError(leaf)
    print('roots',len(keys),'distinct leaves',len(leaves),'leaves lacking a strict term',len(weak),flush=True)
    assert not weak and len(leaves)==1475
    print('Euclidean strictly stable facets [8, 12]. Minimum two under all nonsingular affine images.')

if __name__=='__main__':main()
