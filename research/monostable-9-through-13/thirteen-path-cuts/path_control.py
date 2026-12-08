from pathlib import Path
import json,math
import intervals as q
from bounds import geom,dot
def verify(rec):
    ij=rec['deletions'];ns,bs,pts,f,adj,data=q.base_control(ij);n,h=rec['normal'],rec['offset'];removed=[]
    for i,p in enumerate(pts):
        v=dot(n,p)-h;assert v
        if v>0:removed.append(i)
    assert sorted(rec['path'])==removed
    ns=ns+[n];bs=bs+[h];pts,w,m=geom(ns,bs);center=[x/w for x in m]
    H=[b-dot(v,center) for v,b in zip(ns,bs)]
    margin=[min(dot(v,v)*H[j]-dot(v,u)*H[i] for j,u in enumerate(ns) if i!=j) for i,v in enumerate(ns)]
    assert all(margin)
    return dict(vertices=len(pts),stable=[i for i,s in enumerate(margin) if s>0])
