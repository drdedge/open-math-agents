"""Exact capped-barycentric lifted Gram certificate replay."""
from itertools import combinations_with_replacement
from pathlib import Path
import gzip,json,re,sys
N=10
pairs=[(a,b) for b in range(N) for a in range(b+1)]
D=len(pairs)
def col(a,b):return pairs.index((min(a,b),max(a,b)))
unit=[{i:1} for i in range(N)]
def linear(*args):
    result={}
    for scale,d in args:
        for key,x in d.items():result[key]=result.get(key,0)+scale*x
    return result
def sym(a,b):
    # Store one copy of the upper triangle of ab^T+ba^T.
    return [a.get(i,0)*b.get(j,0)+a.get(j,0)*b.get(i,0) for i,j in pairs]
def forms(tree,root):
    e=unit;depth=[0];fs=[]
    for i,p in enumerate(tree,1):
        depth.append(depth[p]+1)
        fs.append(sym(e[i],linear((1,e[p]),(-1,e[i]))))
    for i,p in enumerate(tree,1):
        for j,d in enumerate(depth):
            if d<depth[i]-1:fs.append(sym(e[i],linear((1,e[i]),(-1,e[j]))))
            elif d==depth[i]-1 and j!=p:fs.append(sym(e[i],linear((1,e[p]),(-1,e[j]))))
    if root>=0:
        fs.append(sym(e[0],linear((-1,e[0]),(-3,e[root]))))
        fs.extend(sym(e[0],linear((1,e[k]),(-1,e[root]))) for k in range(N) if k!=root)
    from fractions import Fraction as F
    bounds=[(0,1),(1,8),(1,4),(347,1000),(27,64),(49,100),(54,100),(58,100)]
    # The first, second, third and fifth exact cosine powers are elementary.
    from math import factorial
    for steps,(nu,den) in enumerate(bounds,1):
        if steps in [1,2,3,5]:continue
        z=F(314159265,10**8*(steps+1))
        cos_hi=sum((-1)**i*z**(2*i)/factorial(2*i) for i in range(7))
        assert cos_hi**(steps+1)<F(nu,den)
    for i in range(1,N):
        p=i
        for num,den in bounds:
            p=tree[p-1]
            fs.append(sym(e[p],linear((num,e[p]),(den,e[i]))))
            if p==0:break
    return fs
def definite(v):
    m=[[v[col(a,b)] for a in range(N)] for b in range(N)]
    prev=1
    for k in range(N):
        cur=m[k][k]
        if cur<=0:return False
        for i in range(k+1,N):
            for j in range(i,N):
                q,r=divmod(cur*m[i][j]-m[i][k]*m[k][j],prev)
                assert not r
                m[i][j]=m[j][i]=q
        prev=cur
    return True
