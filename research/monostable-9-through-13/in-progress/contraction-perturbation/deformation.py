"""Perturb individual polar facets of the nearest exact bistable control."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"thirteen-contraction-9-10"))
from model import D,F
from witness import planes_for,check,points_for
sys.path.insert(0,str(Path(__file__).resolve().parent))
from metric_opt import volume
import numpy as np
import json
from scipy.optimize import minimize
source=json.loads((D/'thirteen-contractions/controls.json').read_text())[0]
edge=tuple(source['edge'])
planes=planes_for(edge,F(source['t']))
base=np.array([[float(F(x,p[3])) for x in p[:3]] for p in planes])
scale=np.array([2000,200,200]);base*=scale
factor=np.array(source['L'],dtype=float)/scale[:,None]
factor/=np.max(abs(factor))
def geometry(a,L):
    v=volume(a)
    if v is None:return
    c,der,w=v
    p=a/(1-a@c)[:,None]
    y=p@L
    vals=y@y.T/np.sum(y*y,axis=1)[:,None]-1
    np.fill_diagonal(vals,-np.inf)
    return vals,w
if __name__=='__main__':
    val,w=geometry(base,factor)
    print('gaps',val.max(axis=1),'blockers',val.argmax(axis=1),'face areas',w)

def chosen_tree(gaps,root,rng,noise):
    weights=gaps+rng.normal(scale=noise,size=gaps.shape)
    assigned={root};links={}
    while len(assigned)<len(gaps):
        _,i,j=max((weights[i,j],i,j) for i in range(len(gaps)) if i not in assigned for j in assigned)
        assigned.add(i);links[i]=j
    return np.array(sorted(links)),np.array([links[i] for i in sorted(links)])

def fit(a,axes,sig,moving,root,children,parents,delta):
    idx=np.asarray(moving)
    nv=len(idx)*3
    x0=np.r_[np.zeros(nv),np.log(sig[1:]/sig[0]),np.zeros(3),-.5]
    fixedrows=np.repeat(np.eye(len(a))[:,idx],3,axis=1)
    derivatives=np.zeros((len(a),3,nv))
    for k,i in enumerate(idx):derivatives[i,:,3*k:3*k+3]=np.eye(3)
    last=None;cache=None
    def evaluate(x):
        nonlocal last,cache
        if last is not None and np.array_equal(x,last):return cache
        last=x.copy()
        z=a.copy();z[idx]+=x[:nv].reshape(-1,3)
        geo=volume(z)
        if geo is None:
            cache=(np.full(len(children),-5.),np.zeros((len(children),len(x))))
            return cache
        c,dc,w=geo
        h=1-z@c;p=z/h[:,None]
        dc=dc[idx].transpose(1,0,2).reshape(3,nv)
        dh=np.einsum('ikm,k->im',derivatives,c)+z@dc
        dp=derivatives/h[:,None,None]+p[:,:,None]*dh[:,None,:]/h[:,None,None]
        l1,l2,s,t,u=x[nv:nv+5]
        B=np.array([[1.,0,0],[s,np.exp(l1),0],[t,u,np.exp(l2)]])
        U=axes@B
        dB=np.zeros((5,3,3))
        dB[0,1,1]=B[1,1];dB[1,2,2]=B[2,2];dB[2,1,0]=dB[3,2,0]=dB[4,2,1]=1
        y=p@U
        dy=np.concatenate((np.einsum('ikm,kl->ilm',dp,U),np.einsum('ij,mjk->ikm',p@axes,dB)),axis=2)
        yi,yj=y[children],y[parents]
        sq=(yi*yi).sum(axis=1);ratio=(yi*yj).sum(axis=1)/sq
        slopes=(np.einsum('ij,ijm->im',yj-2*ratio[:,None]*yi,dy[children])+np.einsum('ij,ijm->im',yi,dy[parents]))/sq[:,None]
        cache=ratio-1-x[-1],np.column_stack((slopes,-np.ones(len(children))))
        return cache
    x0[-1]=min(evaluate(x0)[0])+x0[-1]-.001
    res=minimize(lambda x:-x[-1],x0,jac=lambda x:-np.eye(len(x))[-1],
                 bounds=[(-delta,delta)]*nv+[(-7,1),(-8,1)]+[(-4,4)]*3+[(-15,1)],
                 constraints=[{'type':'ineq','fun':lambda x:evaluate(x)[0],'jac':lambda x:evaluate(x)[1]}],
                 method='SLSQP',options={'maxiter':160,'ftol':1e-11})
    x=res.x
    z=a.copy();z[idx]+=x[:nv].reshape(-1,3)
    l1,l2,s,t,u=x[nv:nv+5]
    U=axes@np.array([[1.,0,0],[s,np.exp(l1),0],[t,u,np.exp(l2)]])
    return z,U

def rational(z,U):
    from affine import primitive,dot,det
    # In the rescaled coordinates z, the transformed polar map is U transpose.
    rr=[tuple(primitive([*[F(float(x)).limit_denominator(10**9) for x in row],F(1)])) for row in z]
    try:pts=points_for(rr)
    except (AssertionError,TypeError):return None
    L=[[int(round(x*10**11)) for x in row] for row in U]
    if not det(*L):return None
    q=[dot(L[i],L[j]) for i,j in ((0,0),(1,1),(2,2),(1,2),(0,2),(0,1))]
    gaps=check(pts,q)
    rel=[g/dot(q,__import__('affine').bil(p,p)) for g,p in zip(gaps,pts)]
    return dict(planes=rr,L=L,stable=[i for i,v in enumerate(rel) if v<0],second=str(sorted(rel)[1]),gaps=list(map(str,rel)))

def search():
    rng=np.random.default_rng(2130713)
    axes,sig,_=np.linalg.svd(factor)
    best=-np.inf
    pool=[(base,factor)]
    for k in range(96):
        z,U=pool[0 if k%3 else rng.integers(len(pool))]
        axes,sig,_=np.linalg.svd(U)
        sig=np.maximum(sig,sig[0]*[0,0,[.001,.01,.05,.15][k%4]])
        trial=axes@np.diag(sig)
        gaps,w=geometry(z,trial)
        root=[6,0,7,8][(k//2)%4]
        moving=[[7],[0],[6],[8],[0,7],[6,8],[0,7,6],[0,7,8]][k%8]
        ix,b=chosen_tree(gaps,root,rng,[0,.005,.05,.3][(k//4)%4])
        Z,V=fit(z,axes,sig,moving,root,ix,b,[.03,.12,.35,.7][(k//8)%4])
        geo=geometry(Z,V)
        if geo is None:continue
        val=geo[0].max(axis=1);score=np.sort(val)[1]
        if k==0 or score>best:
            rec=rational(Z,V)
            if rec is None:continue
            best=score;pool.append((Z,V))
            rec.update(iteration=k,moving=moving,root=root)
            Path('best.json').write_text(json.dumps(rec,indent=2)+'\n')
            print(k,score,rec['stable'],moving,flush=True)
            if len(rec['stable'])==1 and all(F(v)!=0 for v in rec['gaps']):break
    print('finished',k+1,flush=True)
if __name__=='__main__':search()
