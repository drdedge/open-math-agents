"""Check sharp prism examples for each possible number of stable caps."""
from pathlib import Path
from fractions import Fraction as F
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from directions import dot,polar,witness

def labels(rows):
    gaps=[max(dot(p,q)-dot(p,p) for j,q in enumerate(rows) if i!=j) for i,p in enumerate(rows)]
    assert all(gaps)
    return [i for i,s in enumerate(gaps) if s<0]

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    for base,b,h,caps in [
        ([(-1,-100),(1,-100),(1,100),(-1,100)],(1,1),4,0),
        ([(0,5),(3,-5),(5,3),(0,6)],(3,1),5,1),
        ([(-1,-1),(1,-1),(1,1),(-1,1)],(1,1),F(1,2),2)
    ]:
        p=polar(base); n=len(p)
        a=(-F(b[0],h),-F(b[1],h),F(1,h))
        stable=labels([(*x,0) for x in p]+[a,tuple(-v for v in a)])
        assert len(stable)==2 and sum(i>=n for i in stable)==caps
        assert witness(p) is None
        print(f'{caps} stable caps, {2-caps} stable sides.')
    p=[tuple(map(F,v)) for v in [(-11,-5),(-9,-10),(-4,-9),(-1,-4),(1,3),(-8,2)]]
    marked=witness(p)
    assert marked and len(labels(marked))==1
    print('Off-centroid control has one strictly stable face about its designated point.')
