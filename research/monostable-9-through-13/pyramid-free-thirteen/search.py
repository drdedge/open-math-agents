"""Continuous deformation search on twelve lateral polar vertices."""
import json
from pathlib import Path
import numpy as np
from scipy.optimize import minimize

folder = Path(__file__).resolve().parent
half = np.array([(-61653,7801),(-60212,19585),(-54424,37537),(-42111,55474),(-23907,69348),(-1158,77235),(24165,77655),(49612,69777),(71261,54429),(89711,30331),(100000,0)])/100000
s = (half[0]+half[-1])/2
ring = np.concatenate([half, 2*s-half[1:-1]])[[3,4,5,6,7,8,9,10,11,14,15,19]]-s
start = np.r_[ring.flatten(), s, 0.]
h = .001
def det(a,b):
    return a[...,0]*b[...,1]-a[...,1]*b[...,0]
def geom(x):
    p=x[...,:24].reshape(-1,12,2)
    q=np.roll(p,-1,axis=1)
    d=det(p,q)
    v=(q-p)[...,[1,0]]*np.array([1,-1])/d[...,None]
    w=np.roll(v,-1,axis=1)
    area=det(v,w)
    g=np.sum((v+w)*area[...,None],axis=1)/(3*area.sum(axis=1)[:,None])
    u=p/(1-(p*g[:,None,:]).sum(axis=2))[...,None]
    shift=x[...,24:26].reshape(-1,1,2)
    a=np.concatenate([u+shift,-3*shift],axis=1)
    z=np.r_[np.ones(12),-3]*h
    gap=np.einsum('bik,bjk->bij',a,a)+z[:,None]*z
    gap=gap-np.diagonal(gap,axis1=1,axis2=2)[:,:,None]
    return gap, -d, -det(q-p,np.roll(q-p,-1,axis=1))
def run(x, branch, ix):
    I=np.eye(len(x))*1e-22j
    def fun(t):
        gap,d,c=geom(t)
        return np.concatenate([gap[:,ix,branch]-t[..., -1:].reshape(-1,1),d-.00001,c-.000001],axis=1)
    result=minimize(lambda t:-t[-1],x,jac=lambda t:-np.eye(len(x))[-1],
        constraints=[dict(type='ineq',fun=lambda t:fun(t)[0],jac=lambda t:fun(t[None,:]+I).imag.T/1e-22)],
        bounds=[(-3,3)]*26+[(-1,1)],method='SLSQP',options=dict(maxiter=160,ftol=2e-11))
    return result.x
def assess(x):
    gap,d,c=geom(x)
    a=gap[0].copy()
    np.fill_diagonal(a,-np.inf)
    vals=a.max(axis=1)
    return np.sort(vals)[1], np.argmin(vals), a, min(d.min(),c.min())
if __name__=='__main__':
    rng=np.random.default_rng(1442)
    pool=[start]
    best=-np.inf
    for k in range(100):
        x=pool[rng.integers(len(pool))].copy()
        if k: x[:26]+=rng.normal(size=26)*rng.choice([.001,.01,.04,.1])
        _,root,a,_=assess(x)
        ix=np.delete(np.arange(13),root)
        b=a[ix].argmax(axis=1)
        if k%3:
            for t in rng.choice(12,size=1+(k%2),replace=False):
                b[t]=np.argsort(a[ix[t]])[-2]
        y=run(x,b,ix)
        score,root,_,valid=assess(y)
        if valid>0 and score>best:
            best=score
            pool.append(y)
            print(k,score,root,valid,flush=True)
            (folder/'best.json').write_text(json.dumps(dict(iteration=k,score=score,x=y.tolist()),indent=2)+'\n')
        if score>1e-8 and valid>0:break
