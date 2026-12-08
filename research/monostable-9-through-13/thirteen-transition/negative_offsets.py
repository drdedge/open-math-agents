"""At zero offset, a missing fixed facet remains missing under any further cut."""
from offset import *
def missing(normal,moving):
    b=[dot(v,v) for v in normal];b[moving]=0
    pts=[set() for _ in normal]
    for ids in combinations(range(len(normal)),3):
        ns=[normal[i] for i in ids];d=det(*ns)
        if not d:continue
        co=[cross(ns[1],ns[2]),cross(ns[2],ns[0]),cross(ns[0],ns[1])]
        x=tuple(Q(sum(b[i]*v[j] for i,v in zip(ids,co)),d) for j in range(3))
        s=[u-dot(v,x) for u,v in zip(b,normal)]
        if min(s)<0:continue
        for i,h in enumerate(s):
            if h==0:pts[i].add(x)
    absent=[]
    for i,v in enumerate(pts):
        ok=any(any(cross(tuple(h-k for h,k in zip(p,r)),tuple(h-k for h,k in zip(q,r))))for p,q,r in combinations(v,3))
        if i!=moving and not ok:absent.append(i)
    return absent
if __name__=='__main__':
    for d in [1,9,10]:
        for i in range(13):
            absent=missing(RES[:d]+RES[d+1:],i)
            assert absent,(d,i)
            print(d,i,absent)
