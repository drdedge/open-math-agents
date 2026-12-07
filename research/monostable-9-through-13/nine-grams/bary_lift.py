"""Common Gram and one set of scaled Gram blocks for each requested polar point."""
import json,sys,math
import numpy as np
from scipy.sparse import block_diag,csc_matrix,coo_matrix,vstack
import clarabel
from robust import base,rooted_trees,N,E,form,positive_definite
from deepen import branch
pairs=[(i,j)for j in range(N)for i in range(j+1)]
ids={p:k for k,p in enumerate(pairs)}
D=len(pairs)
def col(a,b):return ids[tuple(sorted((a,b)))]
def rows(ls,omit):
    blk={}; eq=[]
    offset=1
    for i in ls:
        ks=[k for k in range(N)if k!=i or not omit]
        for k in ks:blk[i,k]=offset;offset+=1
        for a,b in pairs:
            h=col(a,b);r={h:-1}
            for k in ks:r[D*blk[i,k]+h]=1
            eq.append(r)
        for a in range(N):
            r={col(i,a):1}
            for k in ks:r[D*blk[i,k]+col(a,k)]=3
            eq.append(r)
    return blk,eq
def sparse(rs,n):
    I=[];J=[];V=[]
    for i,r in enumerate(rs):
        for j,v in r.items():I.append(i);J.append(j);V.append(v)
    return coo_matrix((V,(I,J)),shape=(len(rs),n)).tocsc()
def coeffs(F):
    return np.stack([F[:,a,b]*(1 if a==b else 2)for a,b in pairs],axis=1)
def solve(tree,root,ls,omit=False,cuts=()):
    fs=np.array(branch(base(tree),0,E[0],root))
    fs=np.array([*fs,*cuts])
    F=csc_matrix(coeffs(fs));blk,eq=rows(ls,omit)
    B=1+len(blk);n=B*D
    EQ=sparse(eq,n)
    H=block_diag([F]*B,format='csc')
    tr=sparse([{b*D+col(a,a):1 for b in range(B)for a in range(N)}],n)
    diag=coo_matrix(([1 if i==j else 2**.5 for b in range(B) for i,j in pairs],(range(n),range(n))),shape=(n,n)).tocsc()
    A=vstack([EQ,tr,-H,-diag],format='csc');v=np.zeros(A.shape[0]);v[len(eq)]=1
    cones=[clarabel.ZeroConeT(len(eq)+1),clarabel.NonnegativeConeT(H.shape[0]),*[clarabel.PSDTriangleConeT(N) for b in range(B)]]
    st=clarabel.DefaultSettings();st.verbose=False;st.max_threads=1;st.max_iter=100
    z=clarabel.DefaultSolver(csc_matrix((n,n)),np.zeros(n),A,v,cones,st).solve()
    print(root,ls,omit,z.status,round(z.solve_time,2),flush=True)
    if str(z.status)in ('Solved','AlmostSolved'):
        return np.asarray(z.x).reshape(B,D)
    for scale in (10**6,10**9,10**12,10**15):
        mult=[int(round(-scale*zz)) for zz in z.z[:len(eq)]]
        ws=np.array([max(0,int(round(scale*zz)))for zz in z.z[len(eq)+1:len(eq)+1+H.shape[0]]],dtype=object).reshape(B,len(fs))
        matrices=np.einsum('bf,fij->bij',ws.astype(float),fs).tolist()
        mats=[-sum((int(w)*f.astype(object)for w,f in zip(row,fs)),np.zeros((N,N),dtype=object))*2 for row in ws]
        for w,r in zip(mult,eq):
            for j,v in r.items():
                b,t=divmod(j,D);a,c=pairs[t];mats[b][a,c]-=w*v*(1+(a==c))
                if a!=c:mats[b][c,a]-=w*v
        if all(positive_definite(M)for M in mats):return dict(labels=ls,omit=omit,weights=ws.tolist(),equal=mult)
if __name__=='__main__':
    name,idx,root,labels=sys.argv[1:5]
    z=solve(rooted_trees()[int(idx)],int(root),list(map(int,labels)),name=='omit')
    if isinstance(z,dict):open(f'/tmp/nine-bary-{name}-{idx}-{root}-{labels}.json','w').write(json.dumps(z))
