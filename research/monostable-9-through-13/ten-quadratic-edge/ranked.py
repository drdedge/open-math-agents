"""Ranked comparisons share a distinct verifier namespace."""
from pathlib import Path
import gzip,json,sys
from itertools import permutations
if not __debug__:raise RuntimeError('Enable assertions for verification')
here=Path(__file__).resolve().parent;prior=here.parent/'ten-physical-roots'
sys.path[:0]=[str(prior/'ten-ranked'),str(prior/'ten-centroid')]
from rank import rows,forms,verify
from geometry import geometry
tr=json.loads((prior/'ten-centroid/targets.json').read_text())
def canonical(p,k):
    for i in range(1,10):
        for j in range(i+1,10):
            if i in p or j in p or p[i-1]!=p[j-1]:continue
            if j in k and (i not in k or k.index(j)<k.index(i)):return False
    return True
for t,labelled,canonical_count in [(113,70,28),(114,56,46),(324,24,24),(431,12,6)]:
    p=tuple(tr[str(t)]);base=forms(p,-1);extra=geometry(p);probe=(1,)+(0,)*9
    db=json.loads(gzip.decompress((here/'proofs'/f'georank-{t}-1000000000.gz').read_bytes()))
    for k,z in db.items():
        o=tuple(map(int,k));assert 1<=len(o)<=4 and len(o)==len(set(o))
        assert verify(base+extra+rows(p,[(probe,o)])[len(base):],z)
    raw=[o for o in permutations(range(10),4)if not any(''.join(map(str,o[:n]))in db for n in range(1,5))]
    assert len(raw)==labelled
    keys=[''.join(map(str,o))for o in raw if canonical(p,o)]
    assert len(keys)==canonical_count
    print(t,*keys)
