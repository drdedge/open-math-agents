"""Replay branch and interval certificates using only standard-library arithmetic."""
from pathlib import Path
from collections import defaultdict
import sys,json
sys.path.insert(0, str(Path(__file__).resolve().parent))
if not __debug__:
    raise RuntimeError("Enable assertions for certificate replay.")
from lifted_ranges import get,cuts
from box_lift import check
from verify import covered
from verify_cap import forms,equalities,D,pairs,definite
from optimized import tighten
from box_lift import intervals
root=Path(__file__).resolve().parent
trees=json.loads((root/'targets.json').read_bytes())
have=defaultdict(set)
for f in sorted((root/'lift-data').glob('*.gz')):
    k,j=map(int,f.stem.split('-'));p=tuple(trees[str(k)]);q=get(f);assert tuple(q['parents'])==p
    assert q['labels'] and len(set(q['labels']))==len(q['labels']) and all(type(i)is int and 0<=i<10 for i in q['labels']) and q['omit'] is True and 0<=j<len(p)+1
    fs=forms(p,j)+cuts(p,j,get(root/'ranges'/f.name));n,eq=equalities(q['labels'])
    assert len(q['weights'])==n and len(q['equal'])==len(eq)
    mats=[]
    for row in q['weights']:
        assert len(row)==len(fs) and all(type(w)is int and w>=0 for w in row)
        mats.append([-2*sum(w*F[t]for w,F in zip(row,fs))for t in range(D)])
    for w,row in zip(q['equal'],eq):
        assert type(w)is int
        for x,v in row.items():
            b,t=divmod(x,D);mats[b][t]-=w*v*(1+(pairs[t][0]==pairs[t][1]))
    assert all(definite(m)for m in mats)
    have[k].add(j)
from foot_block import verify as verify_foot
for f in sorted((root/'foot-block-data').glob('*.gz')):
    prefix, k, j, ls = f.stem.split('-')
    assert prefix == 'moment'
    q = get(f)
    assert int(k) == q['ix'] and q['o'] == [int(j)]
    assert q['ls'] == list(map(int, ls))
    assert verify_foot(q)
    have[int(k)].add(int(j))
for f in sorted((root/'tight-data').glob('*.gz')):
    k=int(f.stem);p=tuple(trees[str(k)])
    for j,(labels,q) in get(f).items():
        j=int(j);assert labels==list(range(10)) and 0<=j<=len(p)
        assert check(p,j,labels,q,get(root/'ranges'/f'{k}-{j}.gz'));have[k].add(j)
from second import rows as second_rows
from verify import cert
nr=0
for f in sorted((root/'second-data').glob('*.gz')):
    k=int(f.stem);p=tuple(trees[str(k)])
    for jj,cs in get(f).items():
        j=int(jj);assert 0<=j<10
        for kk,q in cs.items():
            b=int(kk);assert 0<=b<10 and b!=j and cert(second_rows(p,j,b),q)
        nr+=len(cs)
        if set(map(int,cs))==set(range(10))-{j}:have[k].add(j)
        second_rows.cache_clear()
print('Verified ordered axial disjunction leaves',nr)
if '--ranges' in sys.argv:
    ranges=list((root/'ranges').glob('*.gz'))
    for f in ranges:
        k,j=map(int,f.stem.split('-'));p=tuple(trees[str(k)])
        tighten(p,j,intervals(p,j),get(f))
    print(len(ranges),'verified interval packages')
print('Verified support branches', {k:sorted(v)for k,v in have.items()})
print('Fully excluded trees', sorted(k for k,v in have.items() if covered(tuple(trees[str(k)]),v)))
