"""Independently enclose pi and trigonometric calls, bind the phase table, replay both duals."""
from fractions import Fraction as F
from math import factorial
from pathlib import Path
import gzip
import json
import sys
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root))
from phase_check import cosbox,extrema,NEGLO,Q
import phase_check
from dual_check import verify

def arcsum(x,n):
    return sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(n+1))
a,b=F(1,5),F(1,239)
# Machin identity pi/4=4 arctan(1/5)-arctan(1/239), with alternating bounds.
pl=16*arcsum(a,13)-4*arcsum(b,6)
pu=16*arcsum(a,12)-4*arcsum(b,7)
assert F(314159265,10**8)<pl<pu<F(314159266,10**8)

def central_cos(x,n):
    return sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(n+1))
args={F(i,4) for i in range(721)}
def remember(x):
    args.add(F(x))
    return cosbox(x)
phase_check.cosbox=remember
phase_check.constants()
# Uses outward rational 10^-13 grid endpoints to keep integer sizes modest.
S=10**13
for deg in sorted(args):
    l,h=cosbox(deg)
    if deg>90:
        l,h=-h,-l;deg=180-deg
    if deg==90:
        assert l<=0<=h
        continue
    x=F((S*deg*pl/180).__floor__(),S)
    y=F((S*deg*pu/180).__ceil__(),S)
    assert F(l,Q)<=central_cos(y,13)<=central_cos(x,12)<=F(h,Q)
assert all(x<=y for x,y in zip(NEGLO,NEGLO[1:]))
out=extrema()
assert out==json.loads((root/'cross-gaps.json').read_text())
print('Checked',len(args),'cosine arguments and',len(out),'ordered gaps.')
for name,terms in [('m0_g',23476),('m013_g',86475)]:
    payload=json.loads(gzip.decompress((root/f'local-dual-{name}-7.json.gz').read_bytes()))
    assert payload['j']==7 and payload['name']==name and len(payload['terms'])==terms
    verify(payload)
