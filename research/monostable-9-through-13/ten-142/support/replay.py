"""Exact restrictions on the polar support label in direction minus a8."""
from pathlib import Path
import gzip,json,sys
assert __debug__
here=Path(__file__).resolve().parent
research=Path(sys.argv[1]) if len(sys.argv)>1 else here.parents[1]
sys.path[:0]=[str(research/'ten-142'),str(research/'ten-physical-roots/model')]
from order_check import rows,P
from cov import raw,col,certify
from edge_prefix import model as base
from foot import D,coord
from rules import combine
from primitives import sym,unit
from verify import cert
def get(f):return json.loads(gzip.decompress(f.read_bytes()))
def model(o,labels,w,k,sg):
    n,E,R,G,cones=base(P,o[0],labels,o);X=[coord(t)for t in range(D)]
    # All first-order cone matrices in this model multiply X by nonnegative masses.
    for A in [X,*[slots for d,slots in cones]]:
        for i in range(10):
            if i!=k:R.append(raw((sg,A[col(w,k)]),(-sg,A[col(w,i)])))
    # The opposite support bound for the centered volume also gives a two-sided cap in this direction.
    for A in [X,*[slots for d,slots in cones]]:
        for i in range(10):R.append(raw((3*sg,A[col(w,k)]),(sg,A[col(w,i)])))
    H=[coord((1+k)*D+t)for t in range(D)]
    for j,h in enumerate(labels):
        S=[{}]*D if h==k else [coord((11+9*j+k-(k>h))*D+t)for t in range(D)]
        d=col(w,k);g=col(w,h)
        R.append(raw((3*sg,S[d]),(-sg,H[d]),(sg,H[g])))
        R.append(raw((9*sg,H[d]),(-3*sg,S[d]),(-sg,H[g])))
    return n,E,R,G,cones

for key in ('87963','98763'):
    o=tuple(map(int,key))
    ordinary=get(here/f'gram-{key}.gz')
    physical=get(here/f'physical-{key}.gz')
    for kk,z in ordinary.items():
        k=int(kk)
        signs=[combine((-1,sym(unit[8],unit[k])),(1,sym(unit[8],unit[t]))) for t in range(10) if t!=k]
        assert cert(rows(o)+signs,z)
    for kk,z in physical.items():
        assert certify(model(o,[0,4],8,int(kk),-1),z)
    assert set(map(int,ordinary))|set(map(int,physical))==set(range(2,10))
    print(key,'negative a8 ray can meet only facets 0 and 1')
