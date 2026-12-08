"""Certify height-independent section boxes for the 24 strict controls and tied chart."""
from fractions import Fraction as F
from pathlib import Path
import json
import sys

here = Path(__file__).resolve().parent
top = here.parent
sys.path.insert(0, str(top/"ten-physical-mass/strict"))
import boxes
import physical
sys.path.insert(0, str(top/"ten-gram-supports"))
from verify_space import check, dot

def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    data=json.loads((here/"orders.json").read_text())
    tied=json.loads((here/"tied.json").read_text())
    sources=json.loads((here/"sections.json").read_text())
    assert set(sources)==set(data)|{"tied"} and len(data)==24
    points={**data,"tied":tied}
    boxes.points=physical.points=lambda k:[tuple(F(c,10**8) for c in p) for p in points[k]]
    counts={}
    for key,(labs,pivot,den,dual) in sources.items():
        assert labs==list(range(10)) and den in (150,200)
        rad=F(1,den)
        gap,actual=boxes.bound(key,labs,dual,rad)
        _,_,_,errors,_=boxes.sections(key,rad)
        assert gap>0 and actual==pivot and min(errors)>=rad
        counts[den]=counts.get(den,0)+1
    assert counts=={150:12,200:13}
    assert sources["tied"][2]==200
    print("Twelve strict controls have section radius 1/150, and twelve have radius 1/200.")
    print("The common tied chart has section radius 1/200. All perpendicular coordinates are free.")

    tree,orig=json.loads((top/"ten-all-source/planar-data/431.json").read_text())
    assert tied[0]==[10**8,0]
    assert all(tied[i][0]==tied[j][0] for i,j in [(1,5),(2,6),(3,7),(4,8),(8,9)])
    assert max(abs(p[0]-q[0]) for p,q in zip(tied,orig))*3000>10**8
    for key in data:
        plane=[list(v) for v in tied]
        for i,label in enumerate(key[:-1]):
            plane[int(label)][0]+=100*(i-4)
        assert max(abs(p[0]-q[0]) for p,q in zip(plane,tied))<=400
        normals=[[x,y,z] for (x,y),z in zip(plane,[0,0,0,0,30000,0,0,0,100000,-100000])]
        check(tree,normals)
        xs=[dot(normals[0],q) for q in normals]
        assert len(set(xs))==10 and ''.join(map(str,sorted(range(10),key=xs.__getitem__)))==key
    print("All 24 orders occur strictly within 4/1000000 of this single section center,")
    print("with exact rank three, ten exposed normals and all ten strict capped source tests.")

if __name__=="__main__":
    main()
