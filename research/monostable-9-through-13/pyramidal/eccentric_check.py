"""A rational thirteen-facet example of the strip obstruction with unstable base."""
from fractions import Fraction as F
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'ten-affine-controls'))
from proof_core import geom,dot

def main():
    if not __debug__:raise RuntimeError('Enable assertions for replay.')
    circle=[(5,0),(4,3),(3,4),(0,5),(-3,4),(-4,3),(-5,0),(-4,-3),(-3,-4),(0,-5),(3,-4),(4,-3)]
    U=[(F(8*x,5),F(y,10)) for x,y in circle]
    assert max(abs(y) for x,y in U)<=F(8,12)
    assert max(x*x+y*y for x,y in U)==64
    A=[(x+1,y,F(1,2)) for x,y in U]+[(-3,0,F(-3,2))]
    ns,h,adj=geom(range(13),A,[1]*13)
    assert list(h)==[1]*13
    gaps=[max(dot(n,v)-dot(n,n) for j,v in enumerate(ns) if j!=i)for i,n in enumerate(ns)]
    st=[j for j,s in enumerate(gaps)if s<0]
    assert gaps[-1]>0 and len(st)>=2 and all(z!=0 for z in gaps)
    print('13 genuine facets, unstable base, stable labels',st)
if __name__=='__main__':main()
