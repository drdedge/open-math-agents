"""Capped root weights satisfying the depth-dependent angular expectation inequality."""
from fractions import Fraction as F
from functools import cache
from math import floor,ceil,lcm
from verify_cap import N,col,D
cap=F(10,27)
C=(F(-1),F(0),F(1,8),F(1,4),F(347,1000),F(27,64),F(49,100),F(54,100),F(58,100),F(1),F(1))
@cache
def intervals(tree):
    ds=[0]
    for p in tree:ds.append(ds[p]+1)
    cs=[C[d] for d in ds]
    def best(k,t):
        budget=1-t;value=t*cs[k]
        for c in sorted([cs[q]for q in range(1,N) if q!=k],reverse=True):
            x=min(budget,cap);value+=x*c;budget-=x
        assert not budget
        return value
    bounds=[]
    for k in range(1,N):
        points=sorted({F(0),cap,*[1-n*cap for n in range(N) if 0<=1-n*cap<=cap]})
        good=[]
        for a,b in zip(points,points[1:]):
            v,w=best(k,a)-F(1,3),best(k,b)-F(1,3)
            if v>=0:good.append(a)
            if w>=0:good.append(b)
            if v*w<0:good.append((a*w-b*v)/(w-v))
        assert good
        # Modest outward precision keeps the exact equality coefficients small.
        lo=F(floor(2700*min(good)),2700);hi=F(ceil(2700*max(good)),2700)
        bounds.append((lo,hi))
    return cs,bounds
def build(tree,others):
    cs,bounds=intervals(tuple(tree));labels=list(range(1,N));unit={};eq=[]
    for k in labels:unit[k]=k;unit[~k]=N+k-1
    def form(row):
        den=lcm(*(F(v).denominator for v in row.values()))
        return {k:int(v*den)for k,v in row.items()if v}
    def allcoords(row):
        r=form(row)
        eq.extend({D*k+t:v for k,v in r.items()}for t in range(D))
    for k,(lo,hi) in zip(labels,bounds):
        allcoords({0:lo-hi,unit[k]:1,unit[~k]:1})
    allcoords({0:sum(lo for lo,hi in bounds)-1}|{unit[k]:1 for k in labels})
    for a in range(N):
        row={col(0,a):F(1)}
        for k,(lo,hi) in zip(labels,bounds):
            t=col(a,k);row[t]=row.get(t,0)+3*lo;row[D*unit[k]+t]=3
        eq.append(form(row))
    b=len(unit)+1;unit['angular']=b
    # b = sum C_k lambda_k - 1/3, lambda_k = lo+W'_k.
    allcoords({0:sum(cs[k]*bounds[k-1][0]for k in labels)-F(1,3),b:-1}|{unit[k]:cs[k]for k in labels})
    for h in others:
        kk=[k for k in range(N) if k!=h]
        w={}
        for k in kk:
            w[k]=len(unit)+1;unit['w',h,k]=w[k]
            b=len(unit)+1;unit['wc',h,k]=b
            allcoords({0:-10,w[k]:27,b:1})
        allcoords({0:-1}|{w[k]:1 for k in kk})
        for a in range(N):eq.append({col(h,a):1}|{D*w[k]+col(a,k):3 for k in kk})
    return unit,eq
