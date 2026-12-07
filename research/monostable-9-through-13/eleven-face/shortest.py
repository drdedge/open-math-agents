"""Combinatorial Gram inequalities for a maximal-parent shortest blocker tree."""
def constraints(par):
    depth=[0]
    for p in par:depth.append(depth[p]+1)
    for t,p in enumerate(par,1):
        for q,e in enumerate(depth):
            if e<depth[t]-1:yield t,t,q
            if e==depth[t]-1 and q!=p:yield t,p,q
