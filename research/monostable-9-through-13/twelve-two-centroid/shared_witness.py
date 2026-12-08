"""Extend full common-mass ten-label witnesses by appending zero-normal branches."""
import json,sys
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations
from verify_cap import forms,pairs
R=Path(__file__).resolve().parent
def canonical(tree,keep):
    def node(i):
        kids=sorted((node(j) for j,p in enumerate(tree,1) if p==i and j in keep))
        return tuple(x for x,_ in kids),(i,*(k for _,js in kids for k in js))
    return node(0)
def check_one(t,seed,dropped):
    assert len(dropped)==len(set(dropped))==2 and all(0<j<12 for j in dropped)
    keep=set(range(12))-set(dropped)
    assert all(i not in keep or p in keep for i,p in enumerate(t,1))
    base,raw,W=seed;shape,old=canonical(base,set(range(10)))
    current,new=canonical(t,keep);assert current==shape
    v=[tuple(map(F,p)) for p in raw];weights=[list(map(F,row)) for row in W]
    mp=dict(zip(new,old));V=[v[mp[i]] if i in keep else (F(0),F(0)) for i in range(12)]
    H=[weights[0][mp[i]] if i in keep else F(0) for i in range(12)]
    gram=[(1+(i!=j))*sum(u*w for u,w in zip(V[i],V[j])) for i,j in pairs]
    assert all(sum(a*b for a,b in zip(row,gram))>=0 for row in forms(t,-1))
    assert sum(H)==1 and all(0<=a<=F(1,4) for a in H) and all(sum(z*p[a] for z,p in zip(H,V))==0 for a in (0,1))
    for i in range(12):
        mu=[weights[1+mp[i]][mp[j]] if j in keep else F(0) for j in range(12)] if i in keep else H
        assert mu[i]==0 and sum(mu)==1 and all(0<=a<=min(F(10,27),4*b) for a,b in zip(mu,H))
        assert all(3*sum(z*p[a] for z,p in zip(mu,V))==-V[i][a] for a in (0,1))
def run():
    base=R.parent/'twelve-centroid'
    targets=json.loads((base/'targets.json').read_text())
    closed={p.name.split('-')[1] for p in base.glob('cert-*--1-0.json.gz')}
    data=json.loads((R/'ten-seeds.json').read_text())
    templates={}
    for key,(t,pts,raw) in data.items():
        s,o=canonical(t,set(range(10)))
        templates[s]=(key,o,[tuple(map(F,p)) for p in pts],[list(map(F,r)) for r in raw])
    out={}
    for k,t in targets.items():
        if k in closed:continue
        for dropped in combinations(range(1,12),2):
            keep=set(range(12))-set(dropped)
            if any(i in keep and p not in keep for i,p in enumerate(t,1)):continue
            s,new=canonical(t,keep)
            if s not in templates:continue
            source,old,v,weights=templates[s]
            check_one(t,data[source],dropped)
            out[k]=[source,list(dropped)];break
    (R/'shared-witnesses.json').write_text(json.dumps(out,separators=(',',':')))
    print('verified all twelve source columns with one centered cone-mass vector on',len(out),'trees')
if __name__=='__main__':run()
