"""Fit a shared second support direction by one SDP per ancestor path signature set."""
import numpy as np
from scipy.sparse import csc_matrix
from solver import clarabel,pack
from verify import trees,signature,paths,check
from adaptive import load2
from shortest import constraints
from pathlib import Path
import json
import ast

def solve(d,i,keys):
    args=[]
    total=d+2
    for l,k in keys:
        par=list(range(d))+([l]+list(range(d+1,d+k)) if k else [])
        n=len(par)+1
        e=np.eye(n)
        j=d+k if k else l
        def mat(a,b):return np.outer(a,b)+np.outer(b,a)
        z=[mat(e[t],e[p]-e[t]) for t,p in enumerate(par,1)]
        z.extend(mat(e[t],e[a]-e[b]) for t,a,b in constraints(par))
        z.append(mat(-e[0],e[0]+3*e[d]))
        f=[mat(-u,e[i]+3*e[j]) for u in e[:d+1]]
        args.append((total,pack(np.array(z)).T,pack(np.array(f)).T,n))
        total+=len(z)
    A=[];b=[];cones=[]
    nw=total-d-2
    bounds=np.zeros((nw+1,total))
    bounds[0,d+2:]=1
    bounds[1:,d+2:]=-np.eye(nw)
    A.append(bounds);b.extend([1]+[0]*nw);cones.append(clarabel.NonnegativeConeT(nw+1))
    for start,Z,F,n in args:
        M=np.zeros((len(F),total))
        M[:,0]=pack(np.eye(n));M[:,1:d+2]=F;M[:,start:start+Z.shape[1]]=Z
        A.append(M);b.extend([0]*len(M));cones.append(clarabel.PSDTriangleConeT(n))
    c=np.zeros(total);c[0]=-1
    cfg=clarabel.DefaultSettings();cfg.verbose=False;cfg.max_threads=1
    sol=clarabel.DefaultSolver(csc_matrix((total,total)),c,csc_matrix(np.vstack(A)),np.array(b),cones,cfg).solve()
    if sol.x[0]<1e-8:return None
    for scale in [1000000,1000000000]:
        w=list(map(int,np.rint(scale*np.array(sol.x[1:d+2]))));out={}
        for (l,k),(start,Z,F,n) in zip(keys,args):
            v=list(map(int,np.rint(scale*np.maximum(sol.x[start:start+Z.shape[1]],0))))+[1]
            try:check(d,l,k,i,w,v,True)
            except AssertionError:break
            out[f'{l},{k}']=v
        else:return w,out

if __name__=='__main__':
    path=Path('joint_tall_weights.json' if __import__('sys').argv[1:] else 'joint_weights.json')
    store=json.loads(path.read_text()) if path.exists() else {}
    db=load2()
    for key,x in store.items():
        d,i,w=ast.literal_eval(key)
        db.setdefault(d,{}).setdefault((i,tuple(w)),set()).update(tuple(map(int,b.split(','))) for b in x)
    import sys
    for d in map(int,sys.argv[1:] or range(4,11)):
        cases=set()
        for t in trees(11):
            pp=list(paths(t))
            for p in pp:
                if len(p)==d:
                    opts=frozenset(signature(p,q) for q in pp)
                    if not any(opts<=v for v in db[d].values()):cases.add(opts)
        for ix,opts in enumerate(sorted(cases,key=lambda a:(len(a),sorted(a)))):
            if any(opts<=v for v in db[d].values()):continue
            for i in range(d+1):
                ans=solve(d,i,sorted(opts))
                if ans:
                    w,x=ans
                    key=str([d,i,w])
                    store[key]=x
                    db[d][(i,tuple(w))]=opts
                    tmp=path.with_suffix('.tmp')
                    tmp.write_text(json.dumps(store,separators=(',',':')));tmp.replace(path)
                    break
            if ix%50==0:print(d,ix,len(cases),len(store),flush=True)
