"""Independently verify root-support branches using integer facet-moment Gram forms."""
from itertools import combinations_with_replacement
from functools import reduce
from math import gcd
from pathlib import Path
import gzip
import json
import sys

N=9
pairs=list(combinations_with_replacement(range(N),2))
dim=len(pairs)
def ix(i,j):return pairs.index((min(i,j),max(i,j)))

def sum_forms(*summands):
    out={}
    for c,row in summands:
        for k,v in row.items():
            out[k]=out.get(k,0)+c*v
    return {k:v for k,v in out.items() if v}

def vector(i):return {i:1}
def dot(u,v):
    f={}
    for i,a in u.items():
        for j,b in v.items():
            q=ix(i,j);f[q]=f.get(q,0)+a*b
    return f

def normal(form):
    d=reduce(gcd,(abs(v)for v in form.values()),0) or 1
    return tuple(sorted((k,v//d) for k,v in form.items() if v))

def gram_rows(tree,j,other=()):
    v=list(map(vector,range(N)))
    x00=dot(v[0],v[0])
    depth=[0]
    for p in tree:depth.append(depth[p]+1)
    fs=[sum_forms((-1,x00),(-3,dot(v[0],v[j])))]
    for i,c,k in other:
        assert type(i)is int and type(k)is int and 0<=i<N and 0<=k<N
        assert len(c)==N and all(type(x)is int for x in c) and any(c)
        direction={t:x for t,x in enumerate(c)}
        fs.append(sum_forms((-1,dot(direction,v[i])),(-3,dot(direction,v[k]))))
    for i,p in enumerate(tree,1):
        xi=dot(v[i],v[i])
        fs.extend((sum_forms((1,dot(v[i],v[p])),(-1,xi)),sum_forms((1,x00),(-1,xi)),xi))
        for k,dk in enumerate(depth):
            if dk<depth[i]-1:
                fs.append(sum_forms((1,xi),(-1,dot(v[i],v[k]))))
            if dk==depth[i]-1 and k!=p:
                fs.append(sum_forms((1,dot(v[i],v[p])),(-1,dot(v[i],v[k]))))

    return set(map(normal,fs))


import os
TREES=json.loads(Path(__file__).with_name('trees.json').read_text())
TREE=int(os.environ.get('NINE_TREE','261'))
EXTRA=json.loads(os.environ.get('NINE_EXTRA','[]'))
def forced(i):
    tr=TREES[TREE]
    paths=[[0]]
    for k,p in enumerate(tr,1):paths.append([*paths[p],k])
    return all(len(q)<len(paths[i]) or i in q for q in paths)
def adjacencies():
    tr=TREES[TREE]
    paths=[[0]]
    for i,p in enumerate(tr,1):paths.append([*paths[p],i])
    pairs=[]
    for i in range(1,N):
        candidates=[k for k,path in enumerate(paths) if i not in path and len(path)>=len(paths[i])-1]
        if len(candidates)==1:
            p=candidates[0]
            assert p==tr[i-1]
            pairs.extend(((i,p),(p,i)))
    return pairs
def historical_probes(j):return [(vector(0),0),({0:-1},j),*((vector(i),TREES[TREE][i-1])for i in range(1,9)if forced(i)),*[(dict((i,-v)for i,v in enumerate(c)if v),k)for _,c,k in EXTRA]]


def rows(tree, branches, ordered=False, minimize=False):
    branches=[*branches,*EXTRA]
    j=branches[0][-1]
    forms=gram_rows(tree,j,branches[1:])
    e=list(map(vector,range(N)))
    for br in branches:
        if len(br)==2:i,j=br;c=e[0]
        else:i,w,j=br;c={k:x for k,x in enumerate(w)}
        if minimize:
            forms.update(normal(dot(c,sum_forms((1,e[k]),(-1,e[j]))))for k in range(N) if k!=j)
        elif ordered:
            forms.update(normal(dot(c,sum_forms((1,e[i]),(3,e[k]))))for k in range(j))
    return [dict(x)for x in sorted(forms)]

def proven_adjacencies():
    tr=TREES[TREE]; paths=[(0,)]
    for i,p in enumerate(tr,1):paths.append((*paths[p],i))
    edges=[]
    for i,p in enumerate(tr,1):
        if all(j==p or i in path or len(path)<len(paths[i])-1 for j,path in enumerate(paths)):
            edges.extend([(i,p),(p,i)])
    if NORM_SIDE:
        assert TREE==278 and NORM_SIDE in (1,2)
        edges.extend([(0,NORM_SIDE),(NORM_SIDE,0)])
    return edges

ID_CUTS=json.loads(os.environ.get('ID_CUTS','[]'))

def ancestor_forms(tree):
    bounds=((0,1),(1,8),(1,4),(347,1000),(27,64),(49,100),(54,100),(58,100))
    result=[]
    for i in range(1,9):
        p=i
        for num,den in bounds:
            p=tree[p-1]
            result.append(sum_forms((num,dot(vector(p),vector(p))),(den,dot(vector(p),vector(i)))))
            if p==0:break
    return result

RANGE_PICKS=json.loads(os.environ.get('RANGE_PICKS','[]'))

BOX_PICKS=json.loads(os.environ.get('BOX_PICKS','[]'))

NORM_SIDE=0
def probes(j):
    out=historical_probes(j)
    if NORM_SIDE:
        assert TREE==278 and NORM_SIDE in (1,2)
        out.append((vector(NORM_SIDE),0))
    return out
