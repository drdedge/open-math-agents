"""Verify a complete classification of the current 54-target weak hierarchy."""
from pathlib import Path
import sys,gzip,json
from primal_all import valid,tests
from verify_cap import pairs
from verify_planar import check
from planar_strict import weights
from verify_cap import replay
here=Path(__file__).parent
cats=json.loads((here/'targets.json').read_bytes())
rem=json.loads((here/'remaining-ten.json').read_bytes())
assert len(rem)==len(cats)==54 and {tuple(p)for p in rem}=={tuple(p)for p in cats.values()}
planar=set();block=set();dual=set()
for k,p in cats.items():
    assert len(p)==9 and all(type(q)is int and 0<=q<i for i,q in enumerate(p,1))
    f=here/'planar-data'/f'{k}.json'
    if f.exists():
        a,v=json.loads(f.read_bytes());assert a==p;check(p,v)
        x=[sum(b*c for b,c in zip(v[i],v[j]))for i,j in pairs]
        assert all(sum(t*u for t,u in zip(row,x))>0 for row in tests(tuple(p)))
        for h in range(10):weights(v,h)
        planar.add(int(k))
    f=here/'all-primal'/f'{k}.gz'
    if f.exists():
        a,x,b=json.loads(gzip.decompress(f.read_bytes()));assert a==p;valid(x,b,p);block.add(int(k))
    f=here/f'cert-{k}--1-0123456789.json.gz'
    if f.exists():
        a=json.loads(gzip.decompress(f.read_bytes()));assert a['parents']==p;replay(f);dual.add(int(k))
assert block and not dual&(block|planar)
allids=set(map(int,cats));missing=allids-(dual|block|planar)
print('Strict planar realizations:',len(planar),sorted(planar))
print('Explicit positive definite block primals:',len(block),sorted(block))
print('Feasible:',len(block|planar),'excluded:',len(dual),'unclassified:',len(missing),sorted(missing))
assert not missing
