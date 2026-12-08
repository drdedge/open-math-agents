"""Replay exact Gram and physical edge-flux exclusions of complete root orders."""
from pathlib import Path
from itertools import permutations
import gzip,json,sys
HERE=Path(__file__).resolve().parent
RESEARCH=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else HERE.parent
SOURCE=RESEARCH/'ten-physical-roots'
sys.path.insert(0,str(SOURCE/'model'))
from edge_prefix import model
from foot import trees
from cov import certify
from primitives import sym,unit
from rules import shape_rows,combine
from verify import cert
P=trees[142]
def get(f):return json.loads(gzip.decompress(f.read_bytes()))
def rows(o):
    ax=[sym(unit[0],u) for u in unit];r=list(shape_rows(P,o[0]))
    order=o[:4]
    for d,k in enumerate(order):r.extend(combine((1,ax[h]),(-1,ax[k]))for h in range(10)if h not in order[:d+1])
    for h in range(10):
        a,b,c=[k for k in order if k!=h][:3]
        r.append(combine((-9,ax[h]),(-10,ax[a]),(-10,ax[b]),(-7,ax[c])))
    for d in range(4,len(o)):r.extend(combine((1,ax[h]),(-1,ax[o[d]]))for h in range(10)if h not in o[:d+1])
    return r
def covered(k,db):return any(k[:i] in db for i in range(1,len(k)+1))
if __name__=='__main__':
    assert __debug__
    db=set(get(SOURCE/'ten-ranked/georank-142-1000000000.gz'))
    for f in (SOURCE/'ten-ranked').glob('lift-142-*.gz'):db.update(get(f))
    starts=[''.join(map(str,o)) for o in permutations(range(10),4) if not covered(''.join(map(str,o)),db)]
    assert starts==['8796','8973','8976','9873','9876']
    ordinary={};physical=set()
    for k in starts:
        for key,dual in get(HERE/'orders'/f'fullorder-{k}.gz').items():
            assert key.startswith(k) and len(key)==len(set(key))
            assert cert(rows(tuple(map(int,key))),dual);ordinary[key]=1
    for f in sorted((HERE/'physical').glob('*.gz')):
        _,labels,key=f.stem.split('-');assert key[:4] in starts and len(key)==len(set(key))
        o=tuple(map(int,key));assert certify(model(P,o[0],list(map(int,labels)),o),get(f))
        physical.add(key)
    total=0;remain=0
    for k in starts:
        possibilities=[k+''.join(z)+'0' for z in permutations(''.join(x for x in '123456789' if x not in k))]
        weak=[q for q in possibilities if not covered(q,ordinary)]
        active=[q for q in weak if not covered(q,physical)]
        total+=len(weak);remain+=len(active)
        print(k,'candidate complete orders',len(weak),'after physical checks',len(active),'possible fifth labels',sorted({q[4]for q in active}))
    assert total==205
    print(len(ordinary),'ordinary Gram duals,',len(physical),'physical duals. Complete orders remaining:',remain,'of 600.')
