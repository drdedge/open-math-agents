from physical import *
from itertools import permutations
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def coeff(q,ps):
    a,b,c=ps;d=det(sub(a,c),sub(b,c))
    if not d:return ()
    u=det(sub(q,c),sub(b,c))/d;w=det(sub(a,c),sub(q,c))/d
    return u,w,1-u-w
def avail(v,h):
    return [(a,b,c) for a,b,c in permutations([i for i in range(len(v)) if i!=h],3) if a<b]
def pt(v,tag):
    a,b,c=tag;return tuple((10*v[a][j]+10*v[b][j]+7*v[c][j])/27 for j in range(2))
def weak(key,h,tags):
    v=points(key);q=tuple(-x/3 for x in v[h]);opts=avail(v,h)
    assert all(tuple(t) in opts for t in tags)
    ps=[pt(v,t) for t in tags];w=coeff(q,ps)
    assert w and min(w)>=0 and sum(w)==1 and all(sum(l*p[j] for l,p in zip(w,ps))==q[j] for j in range(2))
def tree_check(key):
    v=points(key);tree=TS[str(key)];depth=[0]
    for i,p in enumerate(tree,1):depth.append(depth[p]+1)
    for i,p in enumerate(tree,1):
        z=lambda a:dot(v[i],v[a])
        assert z(p)>=z(i)
        for j,d in enumerate(depth):
            if d<depth[i]-1:assert z(i)>=z(j)
            if d==depth[i]-1:assert z(p)>=z(j)
def search():
    import numpy as np
    from scipy.spatial import ConvexHull
    ww={}
    for key in PARAM:
        tree_check(key);v=points(key);record=[]
        for h in range(10):
            ops=avail(v,h);ps=[pt(v,t) for t in ops];hull=ConvexHull(np.asarray(ps,dtype=float)).vertices.tolist();q=tuple(-x/3 for x in v[h])
            for j in range(1,len(hull)-1):
                tags=[ops[i] for i in [hull[0],hull[j],hull[j+1]]];w=coeff(q,[pt(v,t) for t in tags])
                if w and min(w)>=0:break
            weak(key,h,tags);record.append(tags)
        ww[str(key)]=record
    (P/'weak.json').write_text(json.dumps(ww))
if __name__=='__main__':search()
