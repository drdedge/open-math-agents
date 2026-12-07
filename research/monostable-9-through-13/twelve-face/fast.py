"""Exact arrangement restricted to the edges of the strict stability polygons."""
from walls import primitive,cross,Q,rows,body,combinations,Path,json
from math import gcd
def dot(p,q):
    return p[0]*q[0]+p[1]*q[1]+p[2]*q[2]
def reduce(p):
    g=gcd(*p)
    return tuple(x//g for x in p)
def clip(poly,h):
    seg=[]
    a=poly[-1]
    u=dot(a,h)
    for b in poly:
        v=dot(b,h)
        if u*v<0:
            seg.append(reduce(tuple(abs(u)*y+abs(v)*x for x,y in zip(a,b))))
        if v>=0:seg.append(b)
        a,u=b,v
    return seg
def check(rr):
    axis=[(1,0,0),(0,1,0),(0,0,1)]
    forms=set()
    regions=[]
    for hs in rr.values():
        hs=[primitive(h) for h in hs]
        if any(not any(h) for h in hs):continue
        poly=axis
        for h in hs:
            poly=clip(poly,h)
            if len(poly)<3:break
        if len(poly)<3 or not any(dot(cross(poly[0],poly[1]),q) for q in poly[2:]): continue
        boundary=[]
        for p,q in zip(poly,poly[1:]+poly[:1]):
            h=reduce(cross(p,q))
            assert all(dot(v,h)>=0 for v in poly)
            if min(h)<0<max(h):
                boundary.append(h)
                forms.add(h)
        regions.append(boundary)
    def cover(p):
        return sum(all(dot(p,h)>0 for h in hs) for hs in regions)
    best=cover((1,1,1))
    for h in forms:
        pts=set()
        for j in forms.union(axis):
            v=cross(h,j)
            if max(v)<=0:v=tuple(-x for x in v)
            if min(v)>=0 and any(v):pts.add(reduce(v))
        seq=sorted(pts,key=lambda v:(Q(v[0],sum(v)),Q(v[1],sum(v))))
        best=min([best]+[cover(p) for p in seq if min(p)>0])
        for a,b in zip(seq,seq[1:]):
            p=tuple(x+y for x,y in zip(a,b))
            if min(p)>0:best=min(best,cover(p))
    return best
if __name__=='__main__':
    out=[]
    for rem in combinations(range(14),2):
        k=[i for i in range(14) if i not in rem]
        out.append((rem,check(rows(k,body(k)))))
    print('minimum incl. walls:',min(x[1] for x in out))
    Path(__file__).with_name('fast.json').write_text(json.dumps(out)+'\n')
