from ctypes import CDLL, c_int, c_double
from dataclasses import dataclass
import sys
import numpy as np
from scipy.optimize import minimize

def arr(ndim):
    return np.ctypeslib.ndpointer(dtype=np.float64,ndim=ndim,flags='C_CONTIGUOUS')
fun=CDLL(str(__import__('pathlib').Path(__file__).resolve().with_name('geometry.so'))).centroid_jacobian
fun.restype=c_int
fun.argtypes=[c_int,arr(2),arr(1),arr(3),arr(1)]

def volume(a):
    a=np.ascontiguousarray(a,dtype=float)
    g=np.empty(3)
    d_g=np.empty((len(a),3,3))
    w=np.empty(len(a))
    if fun(len(a),a,g,d_g,w):
        return g,d_g,w

def metric(x):
    p,q,r,s,t=x
    L=np.array([[1.,0,0],[r,np.exp(p),0],[s,t,np.exp(q)]])
    d=np.zeros((5,3,3))
    d[0,1,1]=L[1,1]
    d[1,2,2]=L[2,2]
    d[2,1,0]=d[3,2,0]=d[4,2,1]=1.
    return L,d

def initial_metric(L):
    L=np.linalg.cholesky(L@L.T)
    L/=L[0,0]
    return np.array([np.log(L[1,1]),np.log(L[2,2]),L[1,0],L[2,0],L[2,1]])

def real_normals(a,x):
    g,d_g,w=volume(a)
    p=a/(1-a@g)[:,None]
    return p@metric(x)[0],g

def optimize(a0,x0,parents=None,iterations=220,sep=.035):
    n=len(a0)
    p0=np.r_[a0.ravel(),x0,-.15]
    off=np.arange(1,n)
    rr,cc=np.triu_indices(n,1)
    total_rows=2*(n-1)+len(rr)
    gauge=np.array([0,1,2])
    a_vars=3*n
    cache_x=None
    cache_value=None
    deriv0=np.eye(a_vars).reshape(n,3,a_vars)

    def eval_x(x):
        nonlocal cache_x,cache_value
        if cache_x is not None and np.array_equal(x,cache_x):
            return cache_value
        cache_x=x.copy()
        a=x[:a_vars].reshape(n,3)
        L,dL=metric(x[a_vars:a_vars+5])
        t=x[-1]
        answer=volume(a)
        if answer is None:
            cache_value=(np.full(total_rows,-10.),np.zeros((total_rows,a_vars+6)))
            return cache_value
        g,d_g,w=answer
        den=1-a@g
        if min(den)<1e-10:
            cache_value=(np.full(total_rows,-10.),np.zeros((total_rows,a_vars+6)))
            return cache_value
        p=a/den[:,None]
        y=p@L
        dotg=np.einsum('i,jik->jk',g,deriv0)+(a@d_g.transpose(1,0,2).reshape(3,a_vars))
        dp=deriv0/den[:,None,None]+p[:,:,None]*(dotg/den[:,None])[:,None,:]
        dy=np.concatenate([np.einsum('ijk,jm->imk',dp,L),np.einsum('ij,kjm->imk',p,dL)],axis=2)
        sq=np.einsum('ij,ij->i',y,y)
        G=y@y.T
        ratio=G/np.maximum(sq[:,None],1e-18)
        if parents is None:
            np.fill_diagonal(ratio,-1e12)
            parent=np.argmax(ratio[1:],axis=1)
        else:
            parent=parents
        row=np.r_[off,np.zeros(n-1,dtype=int)]
        col=np.r_[parent,off]
        selected=ratio[row,col]
        value=np.r_[selected[:n-1]-1-t,1-selected[n-1:]-1e-6]
        slope=(np.einsum('ik,ikm->im',y[col]-2*selected[:,None]*y[row],dy[row])+
               np.einsum('ik,ikm->im',y[row],dy[col]))/np.maximum(sq[row,None],1e-18)
        slope[n-1:]*=-1
        jacobian=np.column_stack([slope,np.r_[-np.ones(n-1),np.zeros(n-1)]])
        diff=y[rr]-y[cc]
        delta=(diff*diff).sum(1)/sq[0]
        dg=(2*np.einsum("ij,ijk->ik",diff,dy[rr]-dy[cc])-2*delta[:,None]*(y[0]@dy[0])[None,:])/sq[0]
        value=np.r_[value,delta-sep**2]
        jacobian=np.r_[jacobian,np.column_stack([dg,np.zeros(len(rr))])]
        cache_value=(value,jacobian)
        return cache_value

    p0[-1]=max(-2.,p0[-1]+min(eval_x(p0)[0][:n-1]))
    fixed=[(a0.flat[i],a0.flat[i]) if i in gauge else (-8.,8.) for i in range(a_vars)]
    res=minimize(lambda x:-x[-1],p0, jac=lambda x:np.r_[np.zeros(len(x)-1),-1.],
        bounds=fixed+[(-7.,4.),(-12.,4.),(-12.,12.),(-12.,12.),(-12.,12.),(-2.,.8)],
        constraints=[{'type':'ineq','fun':lambda x:eval_x(x)[0],'jac':lambda x:eval_x(x)[1]}],
        method='SLSQP',options={'maxiter':iterations,'ftol':4e-10})
    v,j=eval_x(res.x)
    return res,min(v[:n-1])+res.x[-1],min(v[n-1:])
