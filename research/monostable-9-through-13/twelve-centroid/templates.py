"""Search exact root-column primal witnesses on templates admitting leaf duplications."""
from functools import cache
from collections import Counter
import json
from pathlib import Path
from verify_cap import forms,pairs
from profile import validate as validate_profile,generate as generate_profile
import profile as prof
@cache
def canonical(par):
    def subtree(i):return tuple(sorted((subtree(j) for j,p in enumerate(par,1) if p==i)))
    return subtree(0)
def parents(tree):
    a=[]
    def visit(t,i):
        for c in t:a.append(i);visit(c,len(a))
    visit(tree,0);return tuple(a)
@cache
def remove_leaf(tree):
    out=set()
    if len(tree)>1 and () in tree:
        a=list(tree);a.remove(());out.add(tuple(a))
    for i,c in enumerate(tree):
        for sub in remove_leaf(c):out.add(tuple(sorted((*tree[:i],sub,*tree[i+1:]))))
    return out
@cache
def ancestors(tree,n):
    if n==0:return {tree}
    return set().union(*(ancestors(t,n-1) for t in remove_leaf(tree)))
@cache
def model(tree):
    n=len(tree)+1
    proj=list(range(n))+[n-1]*(12-n)
    full=[*tree,*([tree[-1]]*(12-n))]
    P=[(i,j) for j in range(n) for i in range(j+1)];fs=set()
    for f in forms(full,-1):
        row=[0]*len(P)
        for (i,j),w in zip(pairs,f):
            a,b=sorted((proj[i],proj[j]))
            row[P.index((a,b))]+=w*(1+(i!=j))
        if any(row):fs.add(tuple(row))
    return P,sorted(fs)
def run(tree):
    # Use profile algebra with one label per block and template-specific Gram inequalities.
    prof.shape=lambda _:model(tree)
    return generate_profile(tuple(1 for _ in tree))
def recover(tree,block_values):
    tree=tuple(tree);n=len(tree)+1
    prof.shape=lambda _:model(tree)
    P,_=model(tree)
    ix=lambda a,b:P.index(tuple(sorted((a,b))))
    for scale in (10**9,10**12,10**15,10**18):
        W=[[int(round(scale*x)) for x in row] for row in block_values[1:n]]
        err=[sum(w[ix(a,0)]+3*w[ix(a,d)] for d,w in enumerate(W,1)) for a in range(n)]
        for a in range(1,n):W[0][ix(a,0)]-=err[a]
        W[0][0]-=err[0]-3*err[1]
        try:validate_profile((1,)*len(tree),W)
        except AssertionError:continue
        return W
if __name__=='__main__':
    from feasible import witness
    from balance import balanced
    targets=json.loads(Path('targets.json').read_text())
    cases={k:canonical(tuple(p)) for k,p in targets.items() if not witness(p) and not balanced(p)}
    proved={}
    for n in range(7,12):
        hits={}
        for k,s in cases.items():
            if k in proved:continue
            for t in ancestors(s,12-n):hits.setdefault(t,[]).append(k)
        for t,ks in sorted(hits.items(),key=lambda item:-len(item[1])):
            wanted=[k for k in ks if k not in proved]
            if len(wanted)<3:continue
            tree=parents(t);W=run(tree)
            print(n,len(wanted),bool(W),tree,flush=True)
            if W:
                f='primal-'+''.join(map(str,tree))+'.json'
                Path(f).write_text(json.dumps([tree,W],separators=(',',':')))
                proved.update(dict.fromkeys(wanted,f))
                Path('template-map.tmp').write_text(json.dumps(proved,separators=(',',':')))
                Path('template-map.tmp').replace('template-map.json')
