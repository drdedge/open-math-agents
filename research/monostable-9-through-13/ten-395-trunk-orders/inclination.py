"""Exact order-specific lower bounds for q=tan(theta/4)."""
import gzip
import json
from fractions import Fraction as F
from math import ceil, floor
from pathlib import Path
import runpy


def rectangles(start, end):
    trig = runpy.run_path(str(Path(__file__).with_name('short_arm.py')))['trig']
    rectangles = []
    for i in range(start, end):
        a, b = F(i,1000), F(i+1,1000)
        ca, sa = trig(a)
        cb, sb = trig(b)
        assert cb < ca < 0 and 0 < sb < sa
        nlo = F(37,100)
        for t, length, support in [
            (F(1,2), F(11181,10000), F(477,1700)),
            (F(3,10), F(10441,10000), (9-10*F(3425,10000))/17),
            (F(1,5), F(10199,10000), (9-7*F(308,1000))/20),
        ]:
            assert length**2 > 1+t*t
            nlo = max(nlo, 2*support/(-cb-t*sb+length))
        nhi = 1/(1+a*a)**2
        if nlo <= nhi:
            rectangles.append((cb*nhi, ca*nlo, sb*nlo, sa*nhi, nlo*nlo, nhi*nhi))
    return rectangles


def sector_model(model, col, raw, prefix, lo, hi):
    rect = rectangles(lo, hi)
    if prefix.startswith('879'):
        # All faces except 8 have z >= z7; z8 >= -27/64 by depth five.
        assert (9-10*F(27,64))/17 == F(9,32)
        rect = [v for v in rect if v[0] <= -F(9,32)]
    if not rect:
        return None
    lows = [F(floor(min(v[j] for v in rect)*1000),1000) for j in (0,2,4)]
    highs = [F(ceil(max(v[j] for v in rect)*1000),1000) for j in (1,3,5)]
    z, e = [(a+b)/2 for a,b in zip(lows,highs)][:2]
    r2 = max(max((v[0]-z)**2,(v[1]-z)**2) + max((v[2]-e)**2,(v[3]-e)**2)
             for v in rect)
    r2 = F(ceil(10**6*r2),10**6)
    n,eq,ineq,groups,cones = model(prefix)
    for _,s in cones:
        w = s[0]
        for j,a,b in zip((col(0,7),62,col(7,7)),lows,highs):
            ineq.extend([raw((1,s[j]),(-a,w)), raw((-1,s[j]),(b,w))])
        ineq.append(raw((-1,s[col(7,7)]),(2*z,s[col(0,7)]),(2*e,s[62]),(r2-z*z-e*e,w)))
    return n,eq,ineq,groups,cones


def verify(model, col, raw, certify):
    here = Path(__file__).resolve().parent
    trig = runpy.run_path(str(here / 'short_arm.py'))['trig']
    for i in range(493,800):
        _,sa = trig(F(i,1000))
        cb,_ = trig(F(i+1,1000))
        for za,zb,ea,eb,na,_ in rectangles(i,i+1):
            # e6 >= (n - z6 cos(theta))/sin(theta), and z6 >= -1/4.
            assert na > (F(33,100)*sa-cb/4)**2
            if zb < -F(1,4):
                continue
            assert i < 571 and ea > F(453,1000) and na > F(518,1000)**2
            # e6*e7 >= n²-z6*z7, with z6 >= -1/4 and -1/4 <= z7 < 0.
            assert na-min(-za,F(1,4))/4 > F(413,1000)*eb
    print('Every tree-395 realization forces E.a6 > 33/100.')
    print('Prefix 8937 forces q < 571/1000, |a7| > 518/1000, E.a7 > 453/1000 and E.a6 > 413/1000.')
    sectors = {'8793': [493,550,600], '8796': [493,550,600,650], '8976': [493,550]}
    for prefix, endpoints in sectors.items():
        for lo, hi in zip(endpoints,endpoints[1:]):
            m = sector_model(model,col,raw,prefix,lo,hi)
            if m is not None:
                path = here / f'angle-{prefix}-{lo}-{hi}.gz'
                assert certify(m, json.loads(gzip.decompress(path.read_bytes())))
        print(f'Prefix {prefix} forces q > {F(endpoints[-1],1000)}.')
