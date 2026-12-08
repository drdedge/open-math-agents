"""Replay the saved paired control using only the Python standard library."""
import json
from pathlib import Path
from verify_controls import compare, verify, dot
from fractions import Fraction as F

def certificate(pts,k,pa):
    full=compare(pts,k,pa)
    retained=pts[:k]+pts[k+1:]
    v,c,verts,h=verify(pts);w,d,end,z=verify(retained)
    frac=1-v/w
    def classify(p,ref):
        answers=[]
        for i,n in enumerate(p):
            b=dot(n,n);t=(b-dot(n,ref))/b
            foot=tuple(x+t*y for x,y in zip(ref,n))
            gaps=[(dot(m,foot)/dot(m,m)-1,j) for j,m in enumerate(p) if i!=j]
            best=max(gaps);assert best[0]!=0
            answers.append({j for z,j in gaps if z>0})
        return answers
    # Every signed foot slack is affine in the reference point. A common
    # positive blocker at both ends stays positive throughout the segment.
    def segment(p):
        left,right=classify(p,c),classify(p,d)
        stable=[]
        for i,(a,b) in enumerate(zip(left,right)):
            if not a and not b:stable.append(i)
            else:assert a&b
        return stable
    return dict(**full, retained_stable_on_centroid_segment=segment(retained),parent_stable_on_centroid_segment=segment(pts),cap_numerator=str(frac.numerator),cap_denominator=str(frac.denominator))
if __name__=='__main__':
    src=Path(__file__).with_name('paired_control.json')
    obj=json.loads(src.read_text())
    got=certificate(obj['feet'],obj['drop'],obj['parents'])
    assert got==obj['verified']
    print({k:v for k,v in got.items() if not k.startswith(('cap_numerator','cap_denominator'))})
