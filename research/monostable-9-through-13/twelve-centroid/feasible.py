"""Exact one-column primal witness for every tree with three labels at depth at least five."""
from functools import cache
from verify_cap import forms, pairs
# Equal to -root/3 from depth five onward. The last incoming edge is vertical.
chain=((3000,0),(1948,1415),(597,1839),(-480,1476),(-1000,732),(-1000,0))
def witness(parents):
    depth=[0]
    for k in parents:depth.append(depth[k]+1)
    if sum(d>=5 for d in depth)<3:return False
    vec=[chain[min(d,5)] for d in depth]
    tri=[(1 if i==j else 2)*sum(x*y for x,y in zip(vec[i],vec[j])) for i,j in pairs]
    assert all(sum(r*x for r,x in zip(row,tri))>=0 for row in forms(parents,-1))
    # Use three deepest labels, assigning each mu=1/3. W=mu X, Z=(10-27mu)X.
    selected=[i for i,d in enumerate(depth) if d>=5][:3]
    assert all(sum(vec[i][c] for i in selected)==-vec[0][c] for c in range(2))
    return True
