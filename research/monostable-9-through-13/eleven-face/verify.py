"""Replay exact eleven-label exclusions using integers and the standard library."""
import ast
import json
from functools import cache
from pathlib import Path
from collections import Counter

@cache
def trees(n):
    return forest(n-1,1)

@cache
def size(t):
    return 1+sum(map(size,t))

@cache
def forest(n,m):
    if n==0:return [()]
    return [(t,*f) for j in range(m,n+1) for t in trees(j) for f in forest(n-j,j)
            if not f or j!=size(f[0]) or t<=f[0]]

def paths(t,p=()):
    yield p
    for i,child in enumerate(t):
        yield from paths(child,p+(i,))

def signature(p,q):
    l=next((i for i,(a,b) in enumerate(zip(p,q)) if a!=b),min(len(p),len(q)))
    return l,len(q)-l

def check(d,l,k,i,w,weights,short=False):
    assert 0<=l<=d<=10 and k>=0 and k+d<=10 and 0<=i<=d
    par=list(range(d))+([l]+list(range(d+1,d+k)) if k else [])
    n=len(par)+1
    j=d+k if k else l
    assert len(w)==d+1 and all(type(a) is int for a in w)
    from shortest import constraints
    extra=list(constraints(par)) if short else []
    assert len(weights)==len(par)+len(extra)+2 and all(type(a) is int and a>=0 for a in weights)
    B=[[0]*n for _ in range(n)]
    for t,(p,a) in enumerate(zip(par,weights),1):
        B[t][t]+=2*a
        B[t][p]-=a
        B[p][t]-=a
    for (t,a,b),c in zip(extra,weights[len(par):-2],strict=True):
        B[t][a]-=c
        B[a][t]-=c
        B[t][b]+=c
        B[b][t]+=c
    for s,m,u,c in [(0,d,[1],weights[-2]),(i,j,w,weights[-1])]:
        for a,v in enumerate(u):
            for b,h in ((s,1),(m,3)):
                B[a][b]+=v*c*h
                B[b][a]+=v*c*h
    previous=1
    for a in range(n):
        pivot=B[a][a]
        assert pivot>0
        for b in range(a+1,n):
            for c in range(b,n):
                numerator=pivot*B[b][c]-B[a][b]*B[a][c]
                v,r=divmod(numerator,previous)
                assert r==0
                B[b][c]=B[c][b]=v
        previous=pivot

def verified_direct():
    blocked={}
    for file in ['weights.json','short_weights.json','joint_weights.json','joint_tall_weights.json']:
        path=Path(__file__).with_name(file)
        if not path.exists():continue
        data=json.loads(path.read_text())
        for key,alternatives in data.items():
            d,i,w=ast.literal_eval(key)
            cover=blocked.setdefault(d,{}).setdefault((i,tuple(w)),set())
            for branch,weights in alternatives.items():
                l,k=map(int,branch.split(','))
                check(d,l,k,i,w,weights,file!='weights.json')
                cover.add((l,k))
    from argmin import load
    load(blocked)
    return blocked

def main():
    blocked=verified_direct()
    passed=Counter()
    total=Counter()
    for tree in trees(11):
        pp=list(paths(tree))
        h=max(map(len,pp))
        total[h]+=1
        for p in pp:
            d=len(p)
            if d<4:continue
            branches={signature(p,q) for q in pp}
            if not any(branches<=cover for cover in blocked.get(d,{}).values()):break
        else:passed[h]+=1
    assert sum(total.values())==1842
    print('height excluded total')
    for h in sorted(total):print(h,passed[h],total[h])
    print('Overall',sum(passed.values()),sum(total.values()))
if __name__=='__main__':main()
