"""Verify branchwise lower bounds on the physical mass and mean on facet 8."""
import gzip
import json
from fractions import Fraction as F
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'ten-395-tilted-orders'))
from replay import tilted_model
from cov import certify,col,raw
from foot import coord


def model(prefix,which,cap,strengthen):
    order = list(map(int,prefix))
    n,equations,rows,groups,cones = tilted_model(order,[0])
    cones = [(d,s) for d,s in cones if d==11]
    horizontal = 20*55
    def weighted(row):
        return [*[coord(55*row+i) for i in range(55)],{},
                *[coord(horizontal+9*row+i) for i in range(9)],coord(55*row)]
    reference = weighted(9) if which=='mean' else weighted(0)
    mu = weighted(18)
    weight = [raw((cap,x),(-1,y)) for x,y in zip(reference,mu)]
    base = [v for v in rows if all(i<55 or horizontal<=i<horizontal+9 for i in v)]
    cones.append((11,weight))
    for row in base:
        rows.append(raw(*[(c,weight[i if i<55 else i-horizontal+56]) for i,c in row.items()]))
    for _,s in cones:
        for j,sign,lower in [(col(0,7),-1,F(1,6)),(61,1,F(1,3)),(62,1,F(3,20)),(58,-1,F(2,35))]:
            rows.append(raw((sign,s[j]),(-lower,s[0])))
    if strengthen:
        assert prefix=='8796'
        q=F(13,20)
        slope=(-1+6*q*q-q**4)/(4*q*(1-q*q))
        for _,s in cones:
            rows.append(raw((-1,s[col(0,7)]),(-F(159,500),s[0])))
            rows.append(raw((1,s[61]),(-1,s[62]),(-slope,s[col(0,6)]),(slope,s[col(0,7)])))
    return n,equations,rows,groups,cones


def main():
    for path in sorted(here.glob('bound-*.gz')):
        _,prefix,which,nn,dd,mode=path.stem.split('-')
        cap=F(int(nn),int(dd))
        assert mode in ('base','trunk') and which in ('mean','atom')
        dual=json.loads(gzip.decompress(path.read_bytes()))
        assert certify(model(prefix,which,cap,mode=='trunk'),dual)
        if which=='atom':
            lower={'8793':F(61,1000),'8796':F(47,500),'8937':F(57,1000),'8973':F(14,1000),'8976':F(27,500)}[prefix]
            assert 5*lower<cap or (5*lower-cap)**3<64*lower**4
            assert F(16,3)**3*lower<125
        print(f'Prefix {prefix}: {"mean_8(s0)" if which=="mean" else "mu_08"} > {cap}.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    main()
