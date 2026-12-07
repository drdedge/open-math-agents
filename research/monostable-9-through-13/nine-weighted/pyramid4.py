"""Cone-volume cap for vertical facets of {(x,t): x in P, 0<=t<=q(x)}."""
from fractions import Fraction as F
from math import lcm,gcd
from functools import reduce

def scalar(keys, spec):
    face,slack,a,b,mixed=spec
    assert all(type(v)is int for v in (face,slack,a,b,mixed))
    assert 0<=face<9 and 0<=slack<9 and b>0 and mixed in (0,1,2,3)
    t=F(a,b);assert F(-1,3)<=t<=1
    K={tuple(key):i for i,key in enumerate(keys)}
    h={}
    def add(key,value):
        r=K.get(key)
        if r is None:
            assert key[0]+1 in key[1:]
            return
        h[r]=h.get(r,0)+value
    if mixed in (1,3):
        factor=(25-9*t*t) if mixed==1 else (75+20*t-15*t*t)
        add(('X',),20+12*t if mixed==1 else 60+52*t)
        for k in range(9):
            r,s=sorted((face+1,slack+1));add((k,r,s),-4*t if mixed==1 else -12*t)
    else:
        assert t>=0
        factor=(5-3*t) if mixed==0 else (15-5*t)
        add(('X',),4 if mixed==0 else 12)
    add((face,0,0),-factor*(1-t));add((face,0,slack+1),-factor*t)
    den=lcm(*(v.denominator for v in h.values()))
    h={k:int(v*den)for k,v in h.items()if v}
    common=reduce(gcd,h.values(),0)
    return {k:v//common for k,v in h.items()}

def options(keys):
    K=set(map(tuple,keys))
    slacks=[i for i in range(9)if any((k,0,i+1)in K for k in range(9))]
    for i in slacks:
        for k in range(9):
            for m in (0,1,2,3):
                r,s=sorted((i+1,k+1))
                if m in (1,3) and not any((z,r,s)in K for z in range(9)):continue
                for t in ({F(n,d)for d in (2,3,5,8,12)for n in range(-d//3,d+1)if F(n,d)>=F(-1,3) and (m in (1,3) or n>=0)}):
                    yield [k,i,t.numerator,t.denominator,m]

def preferred(idx,j,name,previous):
    from pathlib import Path
    import json
    keep={tuple(r)for r in previous}
    allowed=set(map(int,name.split('_')[0][1:]))
    for source in (name,'m012','a01','f0'):
        p=Path(f'cut4-{idx}-{j}-{source}.json')
        if not p.exists():continue
        for r in json.loads(p.read_text()):
            if r[1] in allowed and (r[-1]in (0,2) or r[0] in allowed):keep.add(tuple(r))
        break
    # retain each scalar witness and always include the simple cap at active endpoints
    return [list(v)for v in sorted(keep)]
