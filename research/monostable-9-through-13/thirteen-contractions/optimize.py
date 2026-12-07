import json
from pathlib import Path
from scipy.optimize import minimize
from scan import *
from metric_opt import metric
from exact import verify
perm=[1,2,0]
def solve(ij,t0,root,mode,init=None,iterations=130):
    i,j=ij;direction=A[j]-A[i]
    # Displacements are expressed in the scale of the original chart axes.
    sx=np.array([.07,1.,1.]);u=direction/sx
    basis=np.linalg.svd(u.reshape(1,3))[2][1:]*sx
    L0=np.zeros(5)
    x0=np.r_[t0,0,0,L0,-.2] if init is None else init.copy()
    last=None
    nonroot=np.delete(np.arange(13),root)
    def evalx(x):
        nonlocal last
        if last is not None and np.array_equal(last[0],x):return last[1:]
        a=chart(ij,x[0],x[1:3]@basis)
        got=volume(a)
        if got is None:
            z=np.full(24,-100.);J=np.zeros((24,9))
        else:
            g,dg,_=got;den=1-a@g
            p=a/den[:,None]
            da=np.vstack([direction,basis]).T
            dc=dg[-1]@da
            dd=a@dc;dd[-1]+=g@da
            dp=p[:,:,None]*dd[:,None,:]/den[:,None,None]
            dp[-1]+=da/den[-1]
            L,dL=metric(x[3:8]);p=p[:,perm]
            y=p@L
            dy=np.concatenate([np.einsum('iqm,qp->ipm',dp[:,perm,:],L),np.einsum('iq,mqp->ipm',p,dL)],axis=2)
            G=y@y.T;di=G.diagonal();ratio=G/di[:,None];np.fill_diagonal(ratio,-np.inf)
            row=np.r_[nonroot,np.full(12,root)]
            col=np.r_[ratio[nonroot].argmax(1),nonroot]
            v=ratio[row,col]
            z=np.r_[v[:12]-1,1-v[12:]]-x[-1]
            slope=(np.einsum('ij,ijk->ik',y[col]-2*v[:,None]*y[row],dy[row])+np.einsum('ij,ijk->ik',y[row],dy[col]))/di[row,None]
            slope[12:]*=-1
            J=np.column_stack([slope,-np.ones(24)])
        last=(x.copy(),z,J)
        return z,J
    bounds=[(0,1)]+([(-.3,.3)]*2 if mode else [(0,0)]*2)+[(-5,5),(-5,5)]+[(-8,8)]*3+[(-2,.1)]
    x0[-1]=min(evalx(x0)[0])+x0[-1]
    r=minimize(lambda x:-x[-1],x0,jac=lambda x:np.r_[np.zeros(8),-1],bounds=bounds,constraints=[dict(type='ineq',fun=lambda x:evalx(x)[0],jac=lambda x:evalx(x)[1])],method='SLSQP',options=dict(maxiter=iterations,ftol=2e-10))
    x=r.x;a=chart(ij,x[0],x[1:3]@basis);got=volume(a)
    if got is None:return
    g=got[0];L=metric(x[3:8])[0];a=a[:,perm]@L;p=(chart(ij,x[0],x[1:3]@basis)/(1-chart(ij,x[0],x[1:3]@basis)@g)[:,None])[:,perm]@L
    G=p@p.T;D=G/G.diagonal()[:,None]-1;np.fill_diagonal(D,-np.inf);m=D.max(1)
    return dict(edge=ij,mode=int(mode),root=int(root),x=x.tolist(),score=float(sorted(m)[1]),margins=m.tolist(),normals=a.tolist())
def check(z):
    a=np.array(z['normals']);feet=a/np.sum(a*a,axis=1)[:,None]
    for k in [7,9,11]:
        v=[[round(q*10**k) for q in f] for f in feet]
        try:r=verify(v)
        except (AssertionError,ZeroDivisionError):continue
        if len(r['stable'])==1:return dict(integer_feet=v,**r)
if __name__=='__main__':
    scan=json.load(open('scan.json'));keep=[];allres=[]
    for mode in (0,1):
        for ij in edges:
            rows=[s for s in scan if s[:2]==list(ij)]
            if not mode:
                best=max(rows,key=lambda s:s[3]);few=min(rows,key=lambda s:(s[-1],-s[3]))
                starts=[]
                for t in sorted(set([.5,best[2],few[2]])):
                    m=score(ij,t)[1]
                    for root in np.argsort(m)[:2]:starts.append((t,root,None))
            else:
                choices=sorted([v for v in allres if v['edge']==ij],key=lambda z:-z['score'])
                starts=[(z['x'][0],z['root'],np.array(z['x'])) for z in choices[:3]]
            for t,root,x in starts:
                z=solve(ij,t,root,mode,x)
                if not z:continue
                if z['score']>0:z['exact']=check(z)
                allres.append(z)
                if z['score']>0 and z['exact']:
                    Path('strict.json').write_text(json.dumps(z));raise SystemExit
            Path('optima.json').write_text(json.dumps(allres,separators=(',',':')))
            print(mode,ij,max(z['score'] for z in allres if z['edge']==ij),flush=True)
