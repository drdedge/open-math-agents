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


TREE=(0,0,1,3,4,5,6,7)
def probes(j):
    # These children occupy singleton depth layers and contain all deeper vertices.
    return [(vector(0),0),({0:-1},j)]+[(vector(i),TREE[i-1]) for i in range(3,9)]
def rows(j):
    f=gram_rows(TREE,j)
    f.update(normal(dot(vector(0),sum_forms((1,vector(k)),(-1,vector(j))))) for k in range(9) if k!=j)
    return [dict(z) for z in sorted(f)]
