"""Outer bounds on projections from the capped opposite polar representation."""
from primitives import sym,unit
def geometry(tree):
    paths=[[0]]
    for i,p in enumerate(tree,1):paths.append(paths[p]+[i])
    depth=list(map(len,paths));fs=[]
    def row(*terms):
        return [sum(s*x for (s,_),x in zip(terms,z)) for z in zip(*(f for s,f in terms))]
    for i,p in enumerate(tree,1):
        I=sym(unit[i],unit[i]);P=sym(unit[i],unit[p])
        poss=[k for k in range(10) if i not in paths[k] and depth[k]>=depth[i]-1]
        forced=all(depth[k]<depth[i] or i in paths[k] for k in range(10))
        for h in range(10):
            H=sym(unit[i],unit[h])
            if forced:fs.append(row((1,P),(-1,H)))
            terms=[(54,H),(162,I)]
            if h!=p:terms.extend([(60,P),(-60,I)])
            terms.extend((15,sym(unit[k],unit[k])) for k in poss if k not in (p,h))
            fs.append(row(*terms))
            if forced:
                q=min(27,10*sum(k!=h for k in poss))
                fs.append(row((9,H),(q,P),(27-q,I)))
    return fs
