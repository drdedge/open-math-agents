import numpy as np
from scipy.sparse import csc_matrix
try:
    import clarabel
except ModuleNotFoundError:
    import sys
    sys.path.insert(0, '/tmp/lts-monostable-clarabel')
    import clarabel

def pack(M):
    n=M.shape[-1]
    return np.stack([M[...,i,j]*(2**.5 if i<j else 1) for j in range(n) for i in range(j+1)],axis=-1)

def unpack(x,n):
    A=np.empty((n,n));k=0
    for j in range(n):
        for i in range(j+1):
            A[i,j]=A[j,i]=x[k]/(2**.5 if i<j else 1)
            k+=1
    return A

def solve(forms,costs):
    n=forms[0].shape[0]
    k=len(forms)
    diag=pack(np.eye(n))
    F=np.array(forms,dtype=float)/np.array(costs)[:,None,None]
    rows=np.vstack([np.r_[np.ones(k),0],np.c_[-np.eye(k),np.zeros(k)],np.c_[pack(F).T,diag]])
    rhs=np.r_[1.,np.zeros(len(rows)-1)]
    cn=[clarabel.ZeroConeT(1),clarabel.NonnegativeConeT(k),clarabel.PSDTriangleConeT(n)]
    sett=clarabel.DefaultSettings()
    sett.verbose=False
    sett.max_threads=1
    sett.max_iter=130
    sett.tol_feas=1e-8
    sett.tol_gap_abs=1e-8
    sett.tol_gap_rel=1e-8
    q=np.r_[np.zeros(k),-1.]
    result=clarabel.DefaultSolver(csc_matrix((k+1,k+1)),q,csc_matrix(rows),rhs,cn,sett).solve()
    gram=unpack(result.z[1+k:],n)
    if result.status not in (clarabel.SolverStatus.Solved,clarabel.SolverStatus.AlmostSolved):
        return None,gram
    w=np.maximum(0.,np.array(result.x[:-1])/costs)
    return w,gram
