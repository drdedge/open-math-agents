"""Independently verify root-support branches using integer facet-moment Gram forms."""
from itertools import combinations_with_replacement
from functools import reduce
from math import gcd
from pathlib import Path
import gzip
import json
import sys

N=8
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
    v=list(map(vector,range(8)))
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
        fs.extend((sum_forms((1,dot(v[i],v[p])),(-1,xi)),sum_forms((99,x00),(-100,xi)),sum_forms((12544000000,xi),(-1,x00))))
        for k,dk in enumerate(depth):
            if dk<depth[i]-1:
                fs.append(sum_forms((1,xi),(-1,dot(v[i],v[k]))))
            if dk==depth[i]-1 and k!=p:
                fs.append(sum_forms((1,dot(v[i],v[p])),(-1,dot(v[i],v[k]))))
        for k in range(i):
            d=sum_forms((1,v[i]),(-1,v[k]))
            fs.append(sum_forms((784000000,dot(d,d)),(-1,x00)))
    return set(map(normal,fs))

def rank_one_psd(form):
    # Build twice the symmetric coefficient matrix from its monomial coefficients.
    M=[[form.get(ix(i,j),0)*(1+(i==j)) for j in range(8)]for i in range(8)]
    if any(M[i][i]<0 for i in range(8)):return False
    k=next((i for i in range(8) if M[i][i]>0),None)
    if k is None:return all(x==0 for row in M for x in row)
    return all(M[i][j]*M[k][k]==M[i][k]*M[j][k] for i,j in pairs)

def tensor(h,f):
    return {dim*i+j:q*v for i,q in h.items()for j,v in f.items()if v*q}

def verify(data,tree,idx,j,other=(),gram_extra=(),positive_extra=(),direct=()):
    assert data['tree']==idx and data['anchors']==[[0,j],*other]
    labels=list(map(tuple,data['variables']))
    assert len(labels)==len(set(labels)) and labels[0]==('X',)
    lookup={v:k for k,v in enumerate(labels)}
    coord={0:1}
    for k,a,b in labels[1:]:
        assert 0<=k<8 and 0<=a<=b<=8 and k+1 not in (a,b)
    ijs={(a,b)for k,a,b in labels[1:]}
    assert (0,0) in ijs
    for k in range(8):
        for a,b in ijs:assert ((k,a,b) in lookup)==(k+1 not in (a,b))

    def weight(k,a,b):
        u=lookup.get((k,a,b));return {} if u is None else {u:1}

    def iso(a,b):
        return sum_forms(*[(1,weight(k,a,b))for k in range(8)])

    positive=[coord]
    eq=[]
    for a,b in ijs:
        if not a:
            e=sum_forms((1,iso(a,b)),(-3,coord))
            eq.extend(tensor(e,{i:1})for i in range(dim))
        elif a==b:
            positive.append(sum_forms((6,coord),(-1,iso(a,b))))
            positive.append(sum_forms((3,iso(a,b)),(-10,coord)))
        for t in range(8):
            e={}
            for k in range(8):
                e.update(tensor(weight(k,a,b),{ix(k,t):1}))
            for s in (a,b):
                if s:
                    ii=ix(s-1,t);e[ii]=e.get(ii,0)+1
            eq.append(e)
        for k in range(8):
            z=weight(k,a,b)
            if not z:continue
            m=weight(k,0,0)
            positive.append(z)
            if b==0:
                positive.append(sum_forms((3,coord),(-4,m)))
            elif a==0:
                positive.append(sum_forms((4,m),(-1,z)))
            else:
                x,y=weight(k,0,a),weight(k,0,b)
                if a==b:
                    positive.extend(sum_forms((1,z),(-2*t,x),(t*t,m))for t in (1,2,3))
                assert x and y
                positive.extend([sum_forms((4,x),(-1,z)),sum_forms((4,y),(-1,z)),sum_forms((1,z),(-4,x),(-4,y),(16,m))])

    es=set(map(normal,eq))
    gs=gram_rows(tree,j,other)
    gs.update(map(normal,gram_extra))
    ds=set(map(normal,direct))
    hs={}
    for h in [*positive,*positive_extra]:
        hs.setdefault(tuple(sorted(h)),[]).append(h)

    def allowed(r):
        rows={}
        for t,v in r.items():
            k,s=divmod(t,dim);rows.setdefault(k,{})[s]=v
        for h in hs.get(tuple(sorted(rows)),[]):
            k0=min(h)
            if any({i:v*h[k0] for i,v in row.items()}!={i:v*h[k] for i,v in rows[k0].items()}for k,row in rows.items()):continue
            f={s:v*(1 if h[k0]>0 else -1) for s,v in rows[k0].items()}
            if normal(f) in gs or rank_one_psd(f):return True
        return False

    total=[0]*(dim*len(labels))
    for w,r0 in data['dual']:
        assert type(w)is int
        r={int(k):v for k,v in r0.items()}
        assert r and all(0<=k<len(total) and type(v)is int and v!=0 for k,v in r.items())
        normalized=normal(r)
        assert normalized in es or (w>=0 and (normalized in ds or allowed(r))),(w,r)
        for k,v in r.items():total[k]+=w*v
    assert total==data['residual']
    margin=-total[0]-12*sum(map(abs,total[1:]))
    assert margin>0
    return len(data['dual']), margin

TREES={91:(0,0,1,2,3,5,6),108:(0,0,1,3,4,5,6),114:(0,1,2,3,4,5,6)}
def main():
    source = Path(__file__).with_name("lifted_gram_certificates.json.gz")
    with gzip.open(source, "rt") as stream:
        families = json.load(stream)
    for case, branches in families.items():
        idx = int(case)
        assert len(branches) == N
        rows = 0
        def replay(j, node, path):
            if 'split' in node:
                i, c = node['split']
                subtrees = node['children']
                assert len(subtrees) == N
                return sum(replay(j, child, [*path, [i,c,k]]) for k,child in enumerate(subtrees))
            count, margin = verify(node, TREES[idx], idx, j, path)
            assert margin > 0
            return count
        for j, data in enumerate(branches):
            rows += replay(j, data, [])
        print(f"Excluded tree {TREES[idx]} across all {N} root support choices using {rows} exact terms")


if __name__ == "__main__":
    main()
