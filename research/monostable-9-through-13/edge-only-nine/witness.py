"""Exact weak feasibility of every tree with three normals at depth at least five."""
from fractions import Fraction as F
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
from check import catalog,depths
def witness(p):
    ds=depths(p);nodes=[i for i,d in enumerate(ds)if d>=5]
    if len(nodes)<3:return False
    levels=[(F(1),F(0))]
    for k in range(4):
        x,y=levels[-1];levels.append(((16*x-12*y)/25,(12*x+16*y)/25))
    levels.append((-F(1,3),F(0)))
    a=[levels[min(5,d)]for d in ds]
    for i,k in enumerate(p,1):
        assert sum(a[i][t]*(a[k][t]-a[i][t])for t in (0,1))>=0
    assert all(sum(a[k][t]/3 for k in nodes[:3])==(-F(1,3) if t==0 else 0)for t in (0,1))
    return True
if __name__=='__main__':print([i for i,p in enumerate(catalog()) if witness(p)])
