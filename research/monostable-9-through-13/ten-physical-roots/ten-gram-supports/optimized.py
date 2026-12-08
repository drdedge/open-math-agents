"""Exact projected Gram intervals, obtained from duals of linear objectives."""
from fractions import Fraction as F
from pathlib import Path
import gzip,json
from primitives import N,D,pairs,definite
from rules import shape_rows

def check_bound(forms,t,sign,rec):
    base,scale,eps,mults=rec
    assert type(base)==type(scale)==type(eps)==int and scale>0 and eps>0
    vals=[0]*D;vals[0]=2*base
    vals[t]-=sign*scale*(2 if pairs[t][0]==pairs[t][1]else 1)
    for i,w in mults:
        assert type(i)==type(w)==int and 0<=i<len(forms)and w>0
        for a,v in enumerate(forms[i]):vals[a]-=w*v
    for a,(i,j)in enumerate(pairs):
        if i==j:vals[a]+=eps
    assert definite(vals)
    return F(2*base+10*eps,2*scale)

def tighten(p,j,old,segments):
    fs=shape_rows(p,j);B=dict(old)
    for t,sign,rec in segments:
        assert type(t)is int and 0<=t<D and sign in(-1,1)
        a,b=B[pairs[t]];bound=check_bound(fs,t,sign,rec)
        B[pairs[t]]=(max(a,-bound),b) if sign==-1 else (a,min(b,bound))
        assert B[pairs[t]][0]<=B[pairs[t]][1]
    return B

def generate(p,j,old):
    import clarabel,numpy as np
    from scipy.sparse import csc_matrix
    fs=shape_rows(p,j);Fmat=np.asarray(fs,dtype=float);mult=np.array([1 if i==k else 2 for i,k in pairs]);norm=np.maximum(1,np.max(abs(Fmat),axis=1))
    E=np.zeros((1,D));E[0,0]=1
    A=csc_matrix(np.vstack((E,-Fmat*mult/norm[:,None],-np.diag(np.sqrt(mult)))))
    b=np.zeros(A.shape[0]);b[0]=1
    ss=clarabel.DefaultSettings();ss.verbose=False;ss.max_threads=1;ss.max_iter=80
    q=np.zeros(D)
    solver=clarabel.DefaultSolver(csc_matrix((D,D)),q,A,b,[clarabel.ZeroConeT(1),clarabel.NonnegativeConeT(len(fs)),clarabel.PSDTriangleConeT(N)],ss)
    result=[]
    for t,(i,k)in enumerate(pairs):
        if t==0:continue
        l,u=old[i,k]
        for sign,old_bound in ((1,u),(-1,-l)):
            q[:]=0;q[t]=-sign;solver.update(q=q);z=solver.solve()
            if str(z.status)not in('AlmostSolved','Solved'):continue
            bound=-z.obj_val
            if bound>float(old_bound)-.003:continue
            size=10**8
            for tol in (10**-5,10**-4,10**-3):
                # w multiply sym-packed rows: concrete Gram objective represented with factor 2.
                rec=[int(np.ceil(size*(bound+tol))),size,int(np.ceil(size*tol)),
                     [(a,int(round(2*size*v/norm[a]))) for a,v in enumerate(z.z[1:1+len(fs)]) if v>1e-10 and round(2*size*v/norm[a])>0]]
                try:final=check_bound(fs,t,sign,rec)
                except AssertionError:continue
                if final<old_bound:result.append([t,sign,rec])
                break
    return result
