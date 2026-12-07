"""Verify the three eight-face trees using lifted facet moments and exact integer arithmetic."""
from itertools import combinations_with_replacement
from functools import reduce
from math import gcd
from pathlib import Path
import base64
import lzma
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
    fs=[] if j is None else [sum_forms((-1,x00),(-3,dot(v[0],v[j])))]
    for i,c,k in other:
        assert type(i)is int and type(k)is int and 0<=i<N and 0<=k<N
        assert len(c)==N and all(type(x)is int for x in c) and any(c)
        direction={t:x for t,x in enumerate(c)}
        fs.append(sum_forms((-1,dot(direction,v[i])),(-3,dot(direction,v[k]))))
    for i,p in enumerate(tree,1):
        xi=dot(v[i],v[i])
        fs.append(sum_forms((1,dot(v[i],v[p])),(-1,xi)))
        for k,dk in enumerate(depth):
            if dk<depth[i]-1:
                fs.append(sum_forms((1,xi),(-1,dot(v[i],v[k]))))
            if dk==depth[i]-1 and k!=p:
                fs.append(sum_forms((1,dot(v[i],v[p])),(-1,dot(v[i],v[k]))))
    return set(map(normal,fs))

def tensor(h,f):
    return {dim*i+j:q*v for i,q in h.items()for j,v in f.items()if v*q}

def basis(data):
    idx=data["tree"];tree=TREES[idx];anc=data["anchors"];j=anc[0][1] if anc else None;other=anc[1:]

    assert data['tree']==idx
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

    # The root and the indicated chain children expose known primal face points.
    es=set(map(normal,eq))
    gs=gram_rows(tree,j,other)

    if j is not None:
        for l in range(j):gs.add(normal(sum_forms((1,vector(ix(0,0))),(3,vector(ix(0,l))))))
    probes=[({0:1},0)]+[({u:1},tree[u-1])for u in range({91:5,108:3,114:1}[idx],8)]
    for i,c,k in other:
        coeff={a:t for a,t in enumerate(c)if t}
        for l in range(8):
            if k!=l:gs.add(normal(dot(coeff,sum_forms((1,vector(l)),(-1,vector(k))))))
        probes.append(({a:-t for a,t in coeff.items()},k))
    ray_set=set()
    for direction,facet in probes:
        den=dot(direction,vector(facet))
        H=weight(facet,0,0)
        for b in range(1,9):
            if (b,b) not in ijs or b==facet+1:continue
            S,T=weight(facet,0,b),weight(facet,b,b)
            numerator=sum_forms((1,den),(-1,dot(direction,vector(b-1))))
            for m,q,e in ((S,T,numerator),(sum_forms((4,H),(-1,S)),sum_forms((16,H),(-8,S),(1,T)),sum_forms((4,den),(-1,numerator)))):
                EH=tensor(H,e)
                EM=tensor(m,e)
                DH=tensor(H,den)
                DM=tensor(m,den)
                DQ=tensor(q,den)
                ray_set.update((normal(sum_forms((3,DM),(-1,EH))),normal(sum_forms((2,DQ),(-1,EM))),
                    normal(sum_forms((6,DM),(1,EM),(-2,EH),(-2,DQ)))))
                for u in range(5):
                    for t in range(5):
                        ray_set.add(normal(sum_forms((8,DQ),(2,EM),(-2*u,EH),(-18*t,DM),(u*u+9*t*t,DH))))
    # All basis rows have canonical integer content independent of numerical solvers.
    H=sorted({normal(h)for h in positive})
    cones=set(ray_set)
    for h in H:
        for f in gs:cones.add(normal(tensor(dict(h),dict(f))))
    return sorted(es),sorted(cones),H

TREES={91:(0,0,1,2,3,5,6),108:(0,0,1,3,4,5,6),114:(0,1,2,3,4,5,6)}

def positive_definite(B):
    """Bareiss elimination gives the exact signs of all leading principal minors."""
    previous=1
    for k in range(8):
        pivot=B[k][k]
        if pivot<=0:return False
        for i in range(k+1,8):
            for j in range(i,8):
                value,rem=divmod(pivot*B[i][j]-B[i][k]*B[k][j],previous)
                assert rem==0
                B[i][j]=B[j][i]=value
        previous=pivot
    return True

def scale_for(norm,C):
    return 10**len(str(norm*C))

def check_payload(data):
    idx=data["tree"]
    # The only variable blocks are X, H_k X, S_ki X, and T_kii X,
    # with slack i taken at faces 0 and 1. On F_i that slack vanishes.
    labels=[('X',)]+[(k,0,0)for k in range(8)]
    for a,b in ((0,1),(0,2),(1,1),(2,2)):
        labels.extend((k,a,b)for k in range(8)if k+1 not in (a,b))
    eq,ineq,nonnegative=basis({'tree':idx,'anchors':[],'variables':labels})
    C=data['C']
    assert type(C)is int and C>0
    D=10**22
    total=[0]*(dim*len(labels))
    def add_term(row,w,scale):
        mul,rem=divmod(D,scale)
        assert rem==0
        for i,v in row:total[i]+=mul*w*v
    ws=data['weights']
    assert len(ws)%2==0
    k=0
    for diff,w in zip(ws[::2],ws[1::2],strict=True):
        assert type(w)is int and type(diff)is int
        k+=diff
        if k<0:
            assert 0<=~k<len(eq)
            row=eq[~k]
        else:
            assert k<len(ineq) and w>=0
            row=ineq[k]
        add_term(row,w,scale_for(sum(abs(v)for _,v in row),C))
    for index,F in data['blocks']:
        assert type(index)is int and 0<=index<len(nonnegative)
        assert len(F)==dim and all(type(x)is int for x in F)
        M=[[F[ix(i,j)]*(1+(i==j))for j in range(8)]for i in range(8)]
        assert positive_definite(M)
        h=nonnegative[index]
        add_term(tensor(dict(h),dict(enumerate(F))).items(),1,scale_for(sum(abs(v)for _,v in h),C))
    margin=-total[0]-12*sum(map(abs,total[1:]))
    assert margin>0
    return len(ws)//2,len(data['blocks']),margin

def verify_three(payload):
    """Accept three whitespace-separated XZ/Base85 tokens, one per tree."""
    if isinstance(payload,str):payload=payload.encode()
    data=[json.loads(lzma.decompress(base64.b85decode(line)))for line in payload.split()]
    assert sorted(d['tree'] for d in data)==sorted(TREES)
    return [(d['tree'],*check_payload(d))for d in data]

if __name__=='__main__':
    for row in verify_three(Path(sys.argv[1]).read_bytes()):print(*row)
