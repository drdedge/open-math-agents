"""Outward rational inertia bounds for the eight orders led by a depth-four facet."""
from fractions import Fraction as F
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from replay import here,top,rows,P,read,cert,sym,unit,combine
from primitives import linear
from rules import paths
import sys
sys.path.insert(0,str(top/'rotational-rings'))
from strips_driver import bounds
assert __debug__
A=F(34657,100000);weight=F(10,27)
depth=[len(v)-1 for v in paths(P)]
assert {i for i,d in enumerate(depth) if d>3}=={4,8,9}
assert depth[4]==depth[8]==4 and F(bounds(144)[1],10**6)**5 < A
gap=F(1,12)-2*weight*(A-F(1,4))
m=weight+gap/(A-F(1,4));threshold=16/(9*(1+1/A))
assert gap>0 and threshold*gap/(weight*(A-F(1,4))+gap)**2 > 1/(6*A)
sep=F(4,3)-threshold/m
assert sep>0
var=F(12,5)*sep**2
assert var>F(157,400)
v=linear((1,unit[8]),(-1,unit[9]))
for k,expected in [('4893',148),('4897',142),('4983',179),('4987',159),('8493',130),('8497',130),('8943',130),('8947',130)]:
    o=tuple(map(int,k));assert depth[o[0]]==4
    b,z=read(here/f'sibling-norm-{k}.gz');assert b==expected
    row=combine((1000,sym(v,v)),(-b,sym(unit[0],unit[0])))
    assert cert(rows(o)+[row],z)
    ratio=var/(F(3,5)*F(b,1000))
    print(k,'covariance condition number exceeds',F(int(100*ratio),100),flush=True)
