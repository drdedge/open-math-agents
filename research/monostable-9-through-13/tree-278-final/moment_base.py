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
CUT4=json.loads(os.environ.get('NINE_CUT4','[]'))
MORE=bool(int(os.environ.get('NINE_MORE','0')))
GPHASE=json.loads(os.environ.get('NINE_GPHASE','[]'))
CUBIC=json.loads(os.environ.get('NINE_CUBIC','[]'))
PHASE=json.loads(os.environ.get('NINE_PHASE','[]'))
SHARPRES=bool(int(os.environ.get('NINE_SHARPRES','0')))
ANCESTOR=bool(int(os.environ.get('NINE_ANCESTOR','0')))
PRODUCTSPECS=json.loads(os.environ.get('NINE_PRODUCTSPECS','[]'))
PRODUCTS=json.loads(os.environ.get('NINE_PRODUCTS','[]'))
RANGEPICKS=json.loads(os.environ.get('NINE_RANGEPICKS','[]'))
SIGNEDBLOCKS=json.loads(os.environ.get('NINE_SIGNEDBLOCKS','[]'))
SIGNEDWALL=json.loads(os.environ.get('NINE_SIGNEDWALL','[]'))
PAIR=False
BOTH=bool(int(os.environ.get('NINE_BOTH','0')))
ORDER=json.loads(os.environ.get("NINE_ORDER","[]"))
def topology():
    tr=TREES[TREE]
    ds=[0]
    edges={i:{i} for i in range(N)}
    for i,p in enumerate(tr,1):
        ds.append(ds[p]+1);edges[p].add(i)
    for u,v in ORDER:
        assert type(u)is int and type(v)is int and 0<=u<N and 0<=v<N and u!=v
        edges[u].add(v)
    for h in range(N):
        for i in range(N):
            if h in edges[i]:edges[i]|=edges[h]
    return ds,edges
def forced(i):
    ds,edges=topology()
    return all(ds[k]<ds[i] or k in edges[i] for k in range(N))
def adjacencies():
    tr=TREES[TREE];ds,edges=topology();pairs=[]
    for i in range(1,N):
        possible=[k for k in range(N)if k not in edges[i] and ds[k]>=ds[i]-1]
        if len(possible)==1:
            p=possible[0];assert p==tr[i-1];pairs.extend(((i,p),(p,i)))
    return pairs
def probes(j):
    extra=[]
    if MORE:
        assert TREE==205 and j==8
        from ray205_check import read_probes
        extra=[({a:v for a,v in enumerate(row["w"])if v},8)for row in read_probes()]
    return [*extra,(vector(0),0),({0:-1},j),*((vector(i),TREES[TREE][i-1])for i in range(1,9)if forced(i)),*[(dict((i,-v)for i,v in enumerate(c)if v),k)for _,c,k in EXTRA]]


def rows(tree, branches, ordered=False, minimize=False):
    branches=[*branches,*EXTRA]
    j=branches[0][-1]
    forms=gram_rows(tree,j,branches[1:])
    for row in GPHASE:
        assert row and all(0<=a<=b<9 and type(w) is int for a,b,w in row)
        forms.add(normal({ix(a,b):w for a,b,w in row}))
    forms.update(normal(sum_forms((1,dot(vector(a),vector(a))),(-1,dot(vector(b),vector(b)))))for a,b in ORDER)
    e=list(map(vector,range(N)))
    for br in branches:
        if len(br)==2:i,j=br;c=e[0]
        else:i,w,j=br;c={k:x for k,x in enumerate(w)}
        if minimize:
            forms.update(normal(dot(c,sum_forms((1,e[k]),(-1,e[j]))))for k in range(N) if k!=j)
        elif ordered:
            forms.update(normal(dot(c,sum_forms((1,e[i]),(3,e[k]))))for k in range(j))
    return [dict(x)for x in sorted(forms)]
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
