"""Exact coverage on the walls of the diagonal metric arrangement."""
from math import gcd,lcm
from audit import Q,N,rows,body,combinations,dot,cross
import json
from pathlib import Path

def primitive(v):
    d=lcm(*(x.denominator for x in v))
    t=tuple(int(x*d) for x in v)
    g=gcd(*t)
    return tuple(x//g for x in t) if g else t

def test(r):
    rr=[[primitive(h) for h in hs] for hs in r.values()]
    forms={h for hs in rr for h in hs if min(h)<0<max(h)}
    axis=[(1,0,0),(0,1,0),(0,0,1)]
    def coverage(p):
        return sum(all(dot(p,h)>0 for h in hs) for hs in rr)
    best=len(rr)
    for h in forms:
        pts=set()
        for j in forms.union(axis):
            v=cross(h,j)
            if max(v)<=0: v=tuple(-x for x in v)
            if min(v)<0 or not any(v):continue
            pts.add(primitive(v))
        if len(pts)<2:continue
        # Normalized lexicographic order is monotone on this line segment.
        seq=sorted(pts,key=lambda v:(Q(v[0],sum(v)),Q(v[1],sum(v))))
        for p in seq:
            if min(p)>0:best=min(best,coverage(p))
        for a,b in zip(seq,seq[1:]):
            p=tuple(x+y for x,y in zip(a,b))
            if min(p)>0:best=min(best,coverage(p))
    return best

if __name__=='__main__':
    out=[]
    for rem in combinations(range(14),2):
        k=[i for i in range(14) if i not in rem]
        out.append((rem,test(rows(k,body(k)))))
    print('minimum on walls',min(x[1] for x in out))
    Path(__file__).with_name('walls.json').write_text(json.dumps(out)+'\n')
