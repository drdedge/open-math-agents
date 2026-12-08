"""Condition the shared covariance/foot model on verified remaining root orderings."""
import foot,cov,optimized
from foot import *
from primitives import sym,unit
from rules import shape_rows as original,combine
from itertools import permutations
prefix='covorder'
ROOTWEIGHT=(1,)+(0,)*9
def added(p,o):
    fs=[];f=[sym(unit[0],u)for u in unit]
    for d,k in enumerate(o):
        fs.extend(combine((1,f[h]),(-1,f[k]))for h in range(10)if h not in o[:d+1])
    for h in range(10):
        a,b,c=[k for k in o if k!=h][:3]
        fs.append(combine((-9,f[h]),(-10,f[a]),(-10,f[b]),(-7,f[c])))
    return fs
