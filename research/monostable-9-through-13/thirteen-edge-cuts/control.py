from bounds import N,geom,dot
import json
from pathlib import Path
def verify(rec):
    ns=[v for i,v in enumerate(N) if i not in rec['drop']];bs=[dot(n,n) for n in ns]
    before,_,_=geom(ns,bs)
    n=rec['integer_normal'];h=rec['integer_offset']
    removed=[sorted(fs) for p,fs in before.items() if dot(n,p)>h]
    assert len(removed)==2 and len(set(removed[0])&set(removed[1]))==2
    assert all(dot(n,p)!=h for p in before)
    ns+=[n];bs+=[h];pts,w,m=geom(ns,bs);c=[x/w for x in m]
    gaps=[]
    for i,(n,h) in enumerate(zip(ns,bs)):
        foot=[x+(h-dot(c,n))*v/dot(n,n) for x,v in zip(c,n)]
        gaps.append(max(dot(nj,foot)/hj-1 for j,(nj,hj) in enumerate(zip(ns,bs)) if i!=j))
    assert all(g!=0 for g in gaps)
    return dict(removed=removed,vertices=len(pts),stable=[i for i,g in enumerate(gaps) if g<0])
