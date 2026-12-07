"""Find a shared second support query by conic programming across all outcomes."""
import numpy as np
import clarabel
from scipy.sparse import csc_matrix, vstack, hstack, block_diag, eye
from search import E,N,form,positive_definite,rooted_trees,height
from conic import pack,solve
import json,sys
from pathlib import Path

def base(tree):
    out=[form(E[i],E[p]-E[i]) for i,p in enumerate(tree,1)]
    ds=[0]
    for p in tree:ds.append(ds[p]+1)
    for i,p in enumerate(tree,1):
        for j,d in enumerate(ds):
            if d<ds[i]-1:out.append(form(E[i],E[i]-E[j]))
            elif d==ds[i]-1 and j!=p:out.append(form(E[i],E[p]-E[j]))
    return out

def leaf(fs):
    weights,_=solve(fs,np.maximum(1,np.linalg.norm(fs,axis=(1,2))))
    if weights is None:return
    for scale in (10**5,10**8,10**11):
        z=np.rint(scale*weights).astype(np.int64)
        if positive_definite(-np.tensordot(z,fs,axes=1)):return z.tolist()

def query(fs,i,skip=()):
    # A positive definite separation for every k using a common free vector c.
    F=csc_matrix(pack(np.array(fs)).T); m=len(fs); s=F.shape[0]
    ks=[k for k in range(N) if k not in skip]
    n=len(ks)
    blocks=[csc_matrix(pack(np.array([form(v,-E[i]-3*E[k]) for v in E])).T) for k in ks]
    A=hstack([block_diag([F]*n),vstack(blocks)])
    C=hstack([-eye(m*n),csc_matrix((m*n,N))])
    A=vstack([C,A],format='csc')
    b=np.r_[np.zeros(m*n),np.tile(-pack(np.eye(N)),n)]
    cones=[clarabel.NonnegativeConeT(m*n),*[clarabel.PSDTriangleConeT(N)for k in ks]]
    settings=clarabel.DefaultSettings();settings.verbose=False;settings.max_threads=1;settings.max_iter=90
    q=np.r_[np.ones(n*m),np.zeros(N)]
    sol=clarabel.DefaultSolver(csc_matrix((len(q),len(q))),q,A,b,cones,settings).solve()
    if str(sol.status) not in ('Solved','AlmostSolved'):return
    x=np.array(sol.x);c=x[-N:]; w=np.maximum(0,x[:-N].reshape(n,m))
    for scale in (100,10000,1000000):
        v=np.rint(c*scale).astype(np.int64)
        zs=np.rint(w*scale).astype(np.int64)
        if all(positive_definite(-np.tensordot(z,fs,axes=1)-form(v,-E[i]-3*E[k])) for k,z in zip(ks,zs)):
            branches=[None]*N
            for k,z in zip(ks,zs):branches[k]=z.tolist()+[1]
            return {'i':i,'w':v.tolist(),'branches':branches}

def run(tree):
    fs=base(tree); children=[]
    for j in range(N):
        new=[*fs,form(E[0],-E[0]-3*E[j]),*[form(E[0],E[k]-E[j])for k in range(N)if k!=j]]
        z=leaf(new)
        if z is None:
            chain=[j]
            while chain[-1]:chain.append(tree[chain[-1]-1])
            for i in dict.fromkeys([0,*reversed(chain),*range(N)]):
                z=query(new,i)
                if z:break
        if z is None:return None
        children.append(z)
    return {'i':0,'w':E[0].tolist(),'branches':children}

if __name__=='__main__':
    trees=rooted_trees()
    start,end=map(int,sys.argv[1:3])
    with open(sys.argv[3],'w') as stream:
        for k in range(start,end):
            z=run(trees[k])
            print(k,height(trees[k]),bool(z),flush=True)
            if z:stream.write(json.dumps(dict(index=k,parents=trees[k],proof=z,mode='root_min'))+'\n');stream.flush()
