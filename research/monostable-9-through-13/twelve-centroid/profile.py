"""Exact witnesses for the root-column relaxation folded onto levels of a tree."""
from math import isqrt
from functools import cache
from pathlib import Path
import json
from verify_cap import forms,pairs
@cache
def shape(hist):
    dep=[0]+[d for d,n in enumerate(hist,1) for _ in range(n)]
    par=[dep.index(d-1) for d in dep[1:]]
    P=[(i,j) for j in range(len(hist)+1) for i in range(j+1)]
    fs=set()
    for f in forms(par,-1):
        row=[0]*len(P)
        for (i,j),w in zip(pairs,f):
            a,b=sorted((dep[i],dep[j]));row[P.index((a,b))]+=w*(1+(i!=j))
        if any(row):fs.add(tuple(row))
    return P,sorted(fs)
def validate(hist,ws):
    P,fs=shape(hist);n=len(hist)+1;q=len(P)
    assert len(ws)==len(hist) and all(len(v)==q and all(type(x)==int for x in v) for v in ws)
    X=list(map(sum,zip(*ws)))
    def ix(a,b):return P.index((min(a,b),max(a,b)))
    assert all(X[ix(a,0)]+3*sum(W[ix(a,d)] for d,W in enumerate(ws,1))==0 for a in range(n))
    for M in [X,*ws,*[[10*k*x-27*w for x,w in zip(X,W)] for k,W in zip(hist,ws)]]:
        assert all(sum(v*y for v,y in zip(M,f))>=0 for f in fs)
        A=[[M[ix(i,j)] for j in range(n)] for i in range(n)]
        prev=1
        for k in range(n):
            cur=A[k][k]; assert cur>0
            for i in range(k+1,n):
                for j in range(k+1,n):
                    A[i][j],r=divmod(cur*A[i][j]-A[i][k]*A[k][j],prev); assert not r
            prev=cur
    return True
def hist_for(tree):
    dep=[0]
    for p in tree:dep.append(dep[p]+1)
    return tuple(dep.count(d) for d in range(1,max(dep)+1))
def generate(hist):
    import numpy as np,clarabel
    from scipy.sparse import csc_matrix, eye, kron, vstack, block_diag
    P,fs=shape(hist);n=len(hist)+1;b=n-1;q=len(P)
    # Ws aggregate equal per-label positive blocks within each level.
    basis=np.vstack([np.ones(b),np.eye(b),10*np.array(hist)[:,None]*np.ones((b,b))-27*np.eye(b)])
    H=kron(basis,csc_matrix(fs)); G=kron(basis,csc_matrix(np.diag([1 if i==j else 2**.5 for i,j in P])))
    eq=np.zeros((n+1,b*q))
    for d in range(1,n):
        for i in range(n):
            eq[i,(d-1)*q+P.index((0,i))]+=1
            eq[i,(d-1)*q+P.index(tuple(sorted((d,i))))]+=3
            eq[-1,(d-1)*q+P.index((i,i))]=1
    A=vstack([eq,-H,-G],format='csc')
    rhs=np.zeros(A.shape[0]);rhs[n]=1
    cones=[clarabel.ZeroConeT(n+1),clarabel.NonnegativeConeT(H.shape[0]),*[clarabel.PSDTriangleConeT(n) for _ in basis]]
    st=clarabel.DefaultSettings();st.verbose=False;st.max_threads=1
    z=clarabel.DefaultSolver(csc_matrix((b*q,b*q)),np.zeros(b*q),A,rhs,cones,st).solve()
    if str(z.status) not in ('Solved','AlmostSolved'):return
    for scale in (10**7,10**10,10**13):
        W=[[int(round(v*scale)) for v in row] for row in np.reshape(z.x,(b,q))]
        ix=lambda i,j:P.index(tuple(sorted((i,j))))
        err=[sum(w[ix(a,0)]+3*w[ix(a,d)] for d,w in enumerate(W,1)) for a in range(n)]
        # Change only first column of W1 symmetrically; correct its diagonal last.
        for a in range(1,n):W[0][ix(a,0)]-=err[a]
        W[0][0]-=err[0]-3*err[1]
        try:validate(hist,W)
        except AssertionError:continue
        return W
if __name__=='__main__':
    from collections import Counter
    targets=json.loads(Path('targets.json').read_text()); counts=Counter(hist_for(t) for t in targets.values())
    out={}
    for h,n in counts.most_common():
        if sum(h[4:])>=3:continue
        W=generate(h)
        if W:
            out[','.join(map(str,h))]=W
            Path('profiles.tmp').write_text(json.dumps(out,separators=(',',':')))
            Path('profiles.tmp').replace('profiles.json')
        print(h,n,bool(W),flush=True)
