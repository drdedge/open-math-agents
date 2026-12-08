"""Exhaust complete projection orders below the thirteen eligible four-label prefixes."""
from itertools import permutations
from pathlib import Path
import gzip,json,sys
assert __debug__
here=Path(__file__).resolve().parent
top=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else here.parents[1]
sys.path[:0]=[str(top/'ten-physical-roots/model'),str(top/'ten-112-conditions')]
from rankcov import original,added
from foot import trees
from primitives import sym,unit
from rules import combine
from verify import cert
from edge_prefix import model as physical
from cov import certify
P=trees[432]
assert P==(0,1,2,3,0,5,6,7,8)
def rows(o):
    fs=original(P,o[0])+added(P,o[:4])
    v=[sym(unit[0],u)for u in unit]
    for d in range(4,len(o)):
        fs.extend(combine((1,v[h]),(-1,v[o[d]]))for h in range(10)if h not in o[:d+1])
    return fs
def read(f):return json.loads(gzip.decompress(f.read_bytes()))
starts='4893 4897 4983 4987 8493 8497 8943 8947 9438 9483 9487 9843 9847'.split()
def main():
    total=duals=0;manifest={}
    for key in starts:
        db=read(here/f'full-{key}.gz')
        for s,z in db.items():
            assert s.startswith(key) and len(s)==len(set(s)) and set(s)<=set('123456789')
            assert cert(rows(tuple(map(int,s))),z)
        remaining=[]
        for perm in permutations(sorted(set('123456789')-set(key))):
            s=key+''.join(perm)+'0'
            if not any(s.startswith(k) for k in db):remaining.append(s)
        manifest[key]=remaining
        total+=len(remaining);duals+=len(db)
        print(key,len(remaining),'eligible full orders')
    assert total==92 and duals==157
    assert json.loads((here/'remaining.json').read_text())==manifest
    print(duals,'integer Gram certificates;',13*120-total,'of 1560 full orders excluded;',total,'remain.')
    keys=['984371', '98472', '98473651', '984762']
    pool=set(sum(manifest.values(),[]))
    assert set(f.stem for f in here.glob('first-*.gz'))=={f'first-049-{k}' for k in keys}
    for k in keys:
        o=tuple(map(int,k))
        assert certify(physical(P,o[0],[0,4,9],o),read(here/f'first-049-{k}.gz'))
        gone={s for s in pool if s.startswith(k)}
        assert gone
        print(k,'physical exclusion verified on',len(gone),'full orders')
        pool-=gone
    assert sorted(pool)==json.loads((here/'physical-remaining.json').read_text())
    assert len(pool)==82
    print(len(pool),'full orders remain after shared physical moment checks.')
    from physical_primal import check
    for k,labels in [('489372615','049'),('984736251','049'),('489372615','0123456789')]:
        assert k+'0' in pool
        o=tuple(map(int,k+'0'));m=physical(P,o[0],list(map(int,labels)),o)
        check(m,read(here/f'primal-{labels}-{k}.gz'))
        print(k+'0','has an integer relaxation witness for',len(labels),'source rows.')
if __name__=='__main__':main()
