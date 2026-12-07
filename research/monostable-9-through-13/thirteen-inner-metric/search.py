"""Optimize the affine metric at each step of a free support-plane search."""
import json,sys
from pathlib import Path
import numpy as np
from scipy.sparse import csc_matrix
from scipy.optimize import minimize
import clarabel
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'nine-constructions'))
from metric_opt import volume
import importlib.util
spec=importlib.util.spec_from_file_location('exact13',root/'thirteen-construction/exact.py')
ex=importlib.util.module_from_spec(spec);spec.loader.exec_module(ex)
I=np.eye(3)
basis=[np.outer(I[i],I[j]) if i==j else (np.outer(I[i],I[j])+np.outer(I[j],I[i]))/np.sqrt(2)
       for j in range(3) for i in range(j+1)]
trace=np.array([np.trace(B)for B in basis]);basis=np.array(basis)
def choose_tree(x,M,root):
    G=x@M@x.T
    V=(G-np.diag(G)[:,None])/np.sum(x*x,axis=1)[:,None]
    np.fill_diagonal(V,-np.inf)
    live={root};edges=[]
    while len(live)<len(x):
        val,i,j=max((V[i,j],i,j)for i in range(len(x)) if i not in live for j in live)
        edges.append((i,j));live.add(i)
    return np.array(sorted(edges)).T
def inner(x,parents,floor):
    i,j=parents;den=(x[i]**2).sum(axis=1)
    coeff=np.einsum('ni,kij,nj->nk',x[i],basis,x[j]-x[i])/den[:,None]
    A=np.vstack([np.r_[trace,0.],np.column_stack((-coeff,np.ones(len(i)))),np.c_[-np.eye(6),np.zeros(6)]])
    rhs=np.r_[1.,np.zeros(len(i)),-floor*trace]
    opts=clarabel.DefaultSettings();opts.verbose=False;opts.max_threads=1;opts.max_iter=100
    sol=clarabel.DefaultSolver(csc_matrix((7,7)),np.r_[np.zeros(6),-1.],csc_matrix(A),rhs,
        [clarabel.ZeroConeT(1),clarabel.NonnegativeConeT(len(i)),clarabel.PSDTriangleConeT(3)],opts).solve()
    if str(sol.status) not in ('Solved','AlmostSolved'):return None
    M=np.einsum('k,kij->ij',sol.x[:6],basis);r=np.einsum('ni,ij,nj->n',x[i],M,x[j]-x[i])/den
    w=np.maximum(0,np.asarray(sol.z[1:len(i)+1]))/den
    h=np.zeros_like(x)
    np.add.at(h,i,(x[j]@M-2*x[i]@M-2*r[:,None]*x[i])*w[:,None])
    np.add.at(h,j,(x[i]@M)*w[:,None])
    return min(r),h,M
def evaluate(a,parents,floor):
    geo=volume(a)
    if geo is None:return
    g,dg,weights=geo;den=1-a@g
    if min(den)<1e-7:return
    x=a/den[:,None]
    result=inner(x,parents,floor)
    if result is None:return
    t,h,M=result
    coeff=(h*x).sum(axis=1)/den
    grad=h/den[:,None]+coeff[:,None]*g+np.einsum('a,iab->ib',coeff@a,dg)
    return t,grad,M,x,weights
def run(a,M,rootidx,floor):
    a=np.ascontiguousarray(a);geo=volume(a)
    if geo is None:return
    z=a/(1-a@geo[0])[:,None];parent=choose_tree(z,M,rootidx)
    best=[-np.inf,None,None]
    def obj(vec):
        arr=vec.reshape(-1,3);result=evaluate(arr,parent,floor)
        if result is None:return 2.,np.zeros_like(vec)
        t,grad,mt,_,_=result
        if t>best[0]:best[:]=[t,arr.copy(),mt]
        return -t,-grad.ravel()
    obj(a.ravel())
    for radius in (.20,.10):
        a0=best[1]
        if a0 is None:break
        bound=np.repeat(np.maximum(.15,np.linalg.norm(a0,axis=1))*radius,3)
        res=minimize(obj,a0.ravel(),jac=True,bounds=list(zip(a0.ravel()-bound,a0.ravel()+bound)),method='L-BFGS-B',
                     options={'maxiter':100,'maxls':30,'ftol':1e-14,'gtol':1e-10})
    return best,parent
def verify_positive(a,M):
    try:L=np.linalg.cholesky(M)
    except np.linalg.LinAlgError:return
    q=a@L;feet=q/(q*q).sum(axis=1)[:,None]
    for scale in (10**8,10**11,10**14):
        pts=[[round(float(v)*scale)for v in p]for p in feet]
        try:result=ex.verify(pts)
        except (AssertionError,ZeroDivisionError):continue
        if len(result['stable'])==1:return {'integer_feet':pts,'result':result}
def main():
    N=np.array(ex.N,dtype=float)
    q=N/np.sum(N*N,axis=1)[:,None]
    # Balanced chart for Reshetov's very thin body, preserving its original metric.
    scale=np.sqrt((q*q).mean(axis=0));chart=q/scale
    M=np.diag(scale**2);M/=np.trace(M)
    seed=np.random.default_rng(31892)
    for epoch in range(4):
        for drop in (0,1,2,3,4,5,6,7,8,9,10,11,12,13):
            a=np.delete(chart,drop,axis=0)
            if epoch:a=a+seed.normal(size=a.shape)*(.014*epoch)
            geo=volume(a)
            if geo is None:continue
            b=a/(1-a@geo[0])[:,None];G=b@M@b.T
            s=G/np.diag(G)[:,None];np.fill_diagonal(s,-np.inf)
            roots=np.argsort(s.max(axis=1))[:2]
            for rid in roots:
                out=run(a,M,int(rid),[2e-4,3e-5,1e-5,1e-6][epoch])
                if not out:continue
                (score,trial,mt),parents=out
                if trial is None:continue
                d=dict(epoch=epoch,drop=drop,root=int(rid),margin=score,parents=parents.tolist(),chart=trial.tolist(),metric=mt.tolist())
                if score>0:
                    d['exact']=verify_positive(trial,mt)
                with open('attempts.jsonl','a') as file:file.write(json.dumps(d,separators=(',',':'))+'\n')
                print(epoch,drop,int(rid),score,bool(d.get('exact')),flush=True)
                if d.get('exact'):return
if __name__=='__main__':main()
