"""Independently verify the selected twelve-face parent arrays, exact exclusions and common-mass witnesses."""
import json,gzip,sys
from fractions import Fraction as F
from pathlib import Path
from verify_cap import replay
from mass_arc import verify
from collections import Counter
from functools import cache
R=Path(__file__).resolve().parent
@cache
def size(t):return 1+sum(map(size,t))
@cache
def forest(n,m):
    if n==0:return [()]
    return [(t,*f) for k in range(m,n+1) for t in forest(k-1,1) for f in forest(n-k,k)
            if not f or k!=size(f[0]) or t<=f[0]]
def parents(t):
    p=[]
    def rec(t,i):
        for c in t:p.append(i);rec(c,len(p))
    rec(t,0);return p
def height(t):
    d=[0]
    for p in t:d.append(d[p]+1)
    return max(d)
def run():
    if not __debug__:raise RuntimeError('assertions required')
    T=json.loads((R/'targets.json').read_text());shapes=forest(11,1)
    assert len(shapes)==4766 and all(parents(shapes[int(k)])==t for k,t in T.items())
    closed=set(json.loads((R/'one-column-closed.json').read_text()))
    assert len(closed)==407 and not closed & T.keys()
    assert Counter(height(t) for t in T.values())=={4:36,5:214}
    all_targets=json.loads((R.parent/'twelve-centroid'/'targets.json').read_text())
    seen=set();taller=set()
    for pattern in ('cert-*--1-*.json.gz','mass-*--1-*.json.gz'):
        for p in sorted(R.glob(pattern)):
            d=json.loads(gzip.decompress(p.read_bytes()));k=p.name.split('-')[1]
            assert k not in closed and parents(shapes[int(k)])==all_targets[k]==d['parents'] and len(d['labels'])==2 and d['labels'][0]==0 and d['omit'] is True
            replay(p)
            if k in T:seen.add(k)
            else:
                assert height(all_targets[k])>=6
                taller.add(k)
    arcs=json.loads((R/'arc-shared.json').read_text())
    for k,(spec,raw) in arcs.items():verify(T[k],spec,raw)
    from shared_witness import check_one
    ext=json.loads((R/'shared-witnesses.json').read_text())
    seeds=json.loads((R/'ten-seeds.json').read_text())
    for k in ext.keys() & T.keys():
        name,dropped=ext[k];check_one(T[k],seeds[name],dropped)
    ext=set(ext)
    shared=ext|set(arcs)
    assert not shared&seen
    print('Disjoint additional dual exclusions by height:',Counter(height(T[k]) for k in seen))
    print('Full common cone-mass witnesses by target height:',Counter(height(T[k]) for k in T.keys()&shared))
    print('Additional taller two-source exclusions:',sorted(map(int,taller)))
    assert not shared & taller
    assert all(k in shared for k,t in T.items() if height(t)==4)
    assert seen|(shared & T.keys())==set(T), 'shallow classification incomplete'
if __name__=='__main__':run()
