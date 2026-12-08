"""Replay all available twelve-face first capped centroid certificates."""
import gzip,json,sys
from pathlib import Path
from functools import cache
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from verify_cap import replay
@cache
def size(t):return 1+sum(map(size,t))
@cache
def trees(n):return forest(n-1,1)
@cache
def forest(n,m):
    if n==0:return [()]
    return [(t,*f) for k in range(m,n+1) for t in trees(k) for f in forest(n-k,k)
            if not f or k!=size(f[0]) or t<=f[0]]
def parents(t):
    ans=[]
    def visit(t,i):
        for c in t:
            ans.append(i);visit(c,len(ans))
    visit(t,0);return ans
def run():
    if not __debug__:raise RuntimeError('Use Python without -O.')
    from fractions import Fraction as F
    from math import comb
    # Cross-multiply the affine-square needle cap from facet-cap.md.
    polynomial=[10*sum(x*y for i,x in enumerate((1,1,1)) for j,y in enumerate((3,2,1)) if i+j==k)
                -27*((1,2,3,0,0)[k]) for k in range(5)]
    shifted=[sum(co*comb(k,j)*F(1,2)**(k-j) for k,co in enumerate(polynomial) if k>=j) for j in range(5)]
    assert shifted==[F(1,8),F(5,2),39,50,10] and all(x>0 for x in shifted)
    # For t=1/2-r in [0,1/2], 39-50t >= 14. The residual quadratic is positive.
    assert 39-50*F(1,2)==14 and F(5,2)**2-4*14*F(1,8)<0
    shapes=trees(12)
    assert len(shapes)==len(set(shapes))==4766
    target=json.loads((ROOT/'targets.json').read_text())
    assert len(target)==2119 and all(parents(shapes[int(k)])==v for k,v in target.items())
    seen=set()
    for p in sorted(ROOT.glob('cert-*--1-*.json.gz')):
        ix=int(p.name.split('-')[1]);assert ix not in seen and str(ix) in target
        data=json.loads(gzip.decompress(p.read_bytes()))
        assert data['parents']==target[str(ix)] and data['labels']==[0] and data['omit'] is True
        replay(p);seen.add(ix)
    print('Independently verified',len(seen),'distinct twelve-face trees outside the 2,647-shape baseline.')
    return seen
if __name__=='__main__':run()
