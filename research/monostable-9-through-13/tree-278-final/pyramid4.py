"""Cone-volume cap for vertical facets of {(x,t): x in P, 0<=t<=q(x)}."""
from fractions import Fraction as F
from math import lcm,gcd
from functools import reduce

GRID5=(F(-1,3),F(0),F(1,4),F(1,2),F(3,4),F(1))

def scalar(keys, spec):
    face,slack,a,b,mixed=spec
    assert all(type(v)is int for v in (face,slack,a,b,mixed))
    assert 0<=face<9 and 0<=slack<9 and b>0 and mixed in (0,1,2,3,4,5,6,7,8,9,10,11,12,13)
    t=F(a,b);assert mixed in (5,6,7,8,10,11,12) or F(-1,3)<=t<=1
    K={tuple(key):i for i,key in enumerate(keys)}
    h={}
    def add(key,value):
        r=K.get(key)
        if r is None:
            assert key[0]+1 in key[1:]
            return
        h[r]=h.get(r,0)+value
    if mixed==13:
        assert a==b==1 and face==slack
        add(('X',),78);add((face,0,0),-176)
        for k in range(9):add((k,slack+1,slack+1),9)
        return {k:v for k,v in h.items() if v}
    if mixed==10:
        assert a==b==1
        add(('X',),10);add((face,0,slack+1),-9)
        return {k:v for k,v in h.items() if v}
    if mixed==11:
        assert 0<=a<9 and b in (1,2,3,4)
        # b represents slack/slack, slack/complement, complement/slack, both complements.
        u=1 if b in (1,2) else -1
        v=1 if b in (1,3) else -1
        f0=0 if u==1 else 4
        g0=0 if v==1 else 4
        r,s=sorted((slack+1,a+1))
        add(('X',),31*(5*f0*g0+5*f0*v+5*g0*u+2*u*v))
        for k in range(9):add((k,r,s),31*u*v)
        add((face,0,0),-100*f0*g0)
        add((face,0,slack+1),-100*g0*u)
        add((face,0,a+1),-100*f0*v)
        add((face,r,s),-100*u*v)
        return {k:v for k,v in h.items() if v}
    if mixed==12:
        # Type 8 with new caps on S and T.
        assert 0<=a<9 and b in (1,2,3,4)
        r,s=sorted((slack+1,a+1))
        cap=F(10,9);tc=F(62,25)
        if b in (1,2):
            add(('X',),F(3,4)*tc);add((face,0,0),-tc);add((face,r,s),-F(3,4))
            add((face,0,(slack if b==1 else a)+1),F(3,2)*cap)
        else:
            add(('X',),2*cap**2)
            add((face,0,slack+1),-2*cap);add((face,0,a+1),-2*cap)
            add((face,r,s),F(9,4)) if b==3 else add((face,0,0),3*tc)
        den=lcm(*(v.denominator for v in h.values()))
        coeff={k:int(v*den)for k,v in h.items()if v}
        common=reduce(gcd,coeff.values(),0)
        return {k:v//common for k,v in coeff.items()}
    if mixed==9:
        assert 0<=t<=1
        add(('X',),12)
        add((face,0,slack+1),-(10+2*t)*(1-t))
        add((face,0,0),-(10+2*t)*4*t/3)
        den=lcm(*(v.denominator for v in h.values()))
        coeff={k:int(v*den)for k,v in h.items()if v}
        common=reduce(gcd,coeff.values(),0)
        return {k:v//common for k,v in coeff.items()}
    if mixed==8:
        assert 0<=a<9 and b in (1,2,3,4)
        r,s=sorted((slack+1,a+1))
        if b in (1,2):
            # Facet Berwald plus Cauchy bounds H*T <= (3/2)*S_i*S_j.
            add(('X',),45);add((face,0,0),-60);add((face,r,s),-15)
            add((face,0,(slack if b==1 else a)+1),36)
        else:
            # Affine product on the facet gives 3*H*T >= 2*S_i*S_j.
            add(('X',),288)
            add((face,0,slack+1),-240);add((face,0,a+1),-240)
            add((face,r,s),225) if b==3 else add((face,0,0),900)
        return {k:v for k,v in h.items() if v}
    if mixed==7:
        assert b in (1,2) and 0<=a<9
        r,s=sorted((slack+1,a+1))
        u,v=sorted((face+1, (slack if b==1 else a)+1))
        add(('X',),82)
        for k in range(9):
            add((k,r,s),5)
            add((k,u,v),-12)
        add((face,r,s),-32)
        return {k:v for k,v in h.items() if v}
    if mixed==6:
        assert b==1 and 0<=a<9*len(GRID5)**2
        ji=a%9
        t=GRID5[a//9%len(GRID5)]
        u=GRID5[a//9//len(GRID5)]
        d=F(2,3)*(1+max(min(-t/3,3*t/5),min(-u/3,3*u/5)))
        r,s=sorted((slack+1,ji+1))
        add(('X',),F(5,6)*(1-F(3,5)*t*u))
        for k in range(9):add((k,r,s),t*u/6)
        add((face,0,0),-d*(1-t)*(1-u))
        add((face,0,slack+1),-d*t*(1-u))
        add((face,0,ji+1),-d*u*(1-t))
        add((face,r,s),-d*t*u)
        den=lcm(*(v.denominator for v in h.values()))
        coeff={k:int(v*den) for k,v in h.items() if v}
        common=reduce(gcd,coeff.values(),0)
        return {k:v//common for k,v in coeff.items()}
    if mixed==5:
        assert b==1 and 0<=a<9
        r,s=sorted((slack+1,a+1))
        add(('X',),6)
        for k in range(9):add((k,r,s),3)
        add((face,r,s),-8)
        return {k:v for k,v in h.items() if v}
    if mixed==4:
        assert t>0
        beta=F(3,10)/t
        c=1-t/2-beta/15
        add(('X',),F(4,5)-F(6,5)*beta*(F(3,5)+F(1,15)))
        add((face,0,slack+1),-c)
        for k in range(9):
            add((k,slack+1,slack+1),F(6,25)*beta)
        den=lcm(*(v.denominator for v in h.values()))
        coeff={k:int(v*den) for k,v in h.items() if v}
        common=reduce(gcd,coeff.values(),0)
        return {k:v//common for k,v in coeff.items()}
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
            for j in slacks:
                if j>=i:
                    yield [k,i,j,1,5]
                    for u in (1,2,3,4):
                        yield [k,i,j,u,11]
                        yield [k,i,j,u,12]
                    for u in (1,2,3,4):yield [k,i,j,u,8]
                    if k in slacks:
                        yield [k,i,j,1,7]
                        if i!=j:yield [k,i,j,2,7]
                    for it in range(len(GRID5)):
                        for iu in range(len(GRID5)):
                            if i!=j or it<=iu:yield [k,i,j+9*(it+len(GRID5)*iu),1,6]
            yield [k,i,1,1,10]
            if k==i:yield [k,i,1,1,13]
            for u in (F(1,4),F(1,2),F(3,4)):
                yield [k,i,u.numerator,u.denominator,9]
            for radius in (F(1,5), F(1,4), F(1,3), F(2,5), F(1,2)):
                yield [k,i,radius.numerator,radius.denominator,4]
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
            if r[1] in allowed and (r[-1]!=7 or r[2] in allowed) and (r[-1] in (0,2,4,9,10) or (r[2]%9 if r[-1] in (5,6,8,11,12) else r[0]) in allowed):keep.add(tuple(r))
        break
    # retain each scalar witness and always include the simple cap at active endpoints
    return [list(v)for v in sorted(keep)]
