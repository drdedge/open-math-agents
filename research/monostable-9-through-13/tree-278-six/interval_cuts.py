"""Linear consequences of attained ranges for facet second moments and bulk covariance."""
from math import gcd,lcm
from fractions import Fraction as F
from pathlib import Path
import gzip,json
import moment_base as mb
from interval_ranges import check
from functools import cache

@cache
def load(tree,j):
    mb.TREE=tree
    data=json.loads(gzip.decompress(Path(__file__).with_name(f'ranges-{tree}-{j}.json.gz').read_bytes()))
    check(tree,j,data)
    out={}
    for ir,cs,lower,n,d,_ in data:
        key=(ir,tuple(cs));lo,hi=out.get(key,(4*sum(x for x in cs if x<0),4*sum(x for x in cs if x>0)))
        if lower:lo=max(lo,F(n,d))
        else:hi=min(hi,F(n,d))
        assert lo<=hi
        out[key]=(lo,hi)
    return out

def normalize(r):
    if not r:return {}
    den=lcm(*(F(v).denominator for v in r.values()))
    v={i:int(a*den) for i,a in r.items()};g=gcd(*v.values())
    return {i:a//g for i,a in v.items() if a}

def options(keys,tree,j):
    lookup={k:t for t,k in enumerate(keys)}
    labels={i for i in range(9) if any((k,0,i+1) in lookup for k in range(9))}
    def var(k,i,h):
        ii,jj=sorted((i,h))
        if k+1 in (ii,jj):return {}
        return {lookup[k,ii,jj]:1}
    add=mb.sum_forms
    for (ir,cs),(lo,hi) in load(tree,j).items():
        if not {i for i,c in enumerate(cs)if c}<=labels:continue
        ray,k=mb.probes(j)[ir]
        H=var(k,0,0)
        pairs=[(i+1,c) for i,c in enumerate(cs)if c];offset=sum(cs)
        S=add(*[(v,var(k,0,i)) for i,v in pairs])
        def second(k):return add(*[(a*b,var(k,i,h)) for i,a in pairs for h,b in pairs])
        T=second(k)
        # Global variance >= (f(point)-mean)^2/15.
        dist=max(lo-offset,offset-hi,0)
        if dist:
            V=add(*[(1,second(z))for z in range(9)])
            yield normalize(add((3,V),(-9*offset**2-dist**2,{0:1})))
        low=4*sum(c for c in cs if c<0);high=4*sum(c for c in cs if c>0)
        # Mean from the two signed nonnegative functions f-low and high-f.
        yield normalize(add((3,S),(-2*low-lo,H)))
        yield normalize(add((-3,S),(2*high+hi,H)))
        for t in range(2*low,2*high+1):
            q=F(t,2)
            # 8t2>=9m²-2md+d²; evaluate its supporting plane
            # at (q,r) with r the closest possible point value to q.
            r=min(max(q,lo),hi)
            if q==r:continue
            yield normalize(add((8,T),(2*r-18*q,S),(9*q*q-r*r,H)))
