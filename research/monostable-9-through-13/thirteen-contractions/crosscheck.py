"""Independent exact vertex/centroid replay for all 36 midpoint contractions."""
from fractions import Fraction as F
from intervals import P,merge,original_edges,poly
from exact import dot,verify
if __name__=='__main__':
    for edge in original_edges():
        planes=tuple(p for i,p in enumerate(P) if i not in edge)+(merge(edge,F(1,2)),)
        _,centroid,_,_=poly(planes)
        feet=[tuple(F(x*p[3],dot(p[:3],p[:3])) for x in p[:3]) for p in planes]
        checked=verify(feet,details=True)
        assert checked['faces']==13 and len(checked['stable'])>=2
        assert tuple(map(F,checked['centroid']))==centroid
    print('All 36 middle-point solids independently checked for activity, centroid and stability.')
