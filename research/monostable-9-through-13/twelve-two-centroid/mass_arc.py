"""Fixed rational planar arcs, with simultaneous capped rows and one centered cone mass."""
import json,itertools
from fractions import Fraction as F
from functools import cache
from pathlib import Path
from math import lcm
from verify_cap import forms,pairs
from twoarc import pts,labels
R=Path(__file__).resolve().parent
def pointset(t,spec):
    if 'edge_t' in spec:
        v=[(F(1),F(0))]
        for parent,value in zip(t,spec['edge_t'],strict=True):
            z=F(value);x,y=v[parent];v.append(((x-z*y)/(1+z*z),(z*x+y)/(1+z*z)))
        return v
    if 'ancestral' not in spec:return pts(t,spec)
    par,old,lookup=spec['ancestral']
    source=pts(par,old)
    return [source[i] if i is not None else (F(0),F(0)) for i in lookup]
def verify(t,spec,raw):
    V=pointset(t,spec);H,*W=[list(map(F,row)) for row in raw];n=len(V)
    den=lcm(*(v.denominator for row in V for v in row))
    x=[tuple(int(a*den) for a in row) for row in V]
    G=[(1+(i!=j))*sum(a*b for a,b in zip(x[i],x[j])) for i,j in pairs]
    assert all(sum(a*b for a,b in zip(r,G))>=0 for r in forms(t,-1))
    assert len(H)==n and len(W)==n and sum(H)==1 and all(0<=h<=F(1,4) for h in H)
    assert all(sum(y*v[a] for y,v in zip(H,x))==0 for a in (0,1))
    for i,w in enumerate(W):
        assert len(w)==n and w[i]==0 and sum(w)==1 and all(0<=z<=min(F(10,27),4*h) for z,h in zip(w,H))
        assert all(3*sum(y*v[a] for y,v in zip(w,x))==-x[i][a] for a in (0,1))
def recover(v,tar,ids,z,caps):
    n=len(v)
    for free in itertools.combinations(ids,3):
        raw=[F(0)]*n
        for i in ids:
            if i in free:continue
            if abs(z[i])<1e-8:continue
            raw[i]=caps[i] if abs(z[i]-float(caps[i]))<1e-8 else F(round(z[i]*10**12),10**12)
        i,j,k=free;a,b,c=v[i],v[j],v[k]
        d=lambda u,v:u[0]*v[1]-u[1]*v[0]
        sub=lambda u,v:tuple(x-y for x,y in zip(u,v))
        A,B=sub(a,c),sub(b,c);det=d(A,B)
        if not det:continue
        mass=1-sum(raw);q=tuple(t-sum(w*u[s] for w,u in zip(raw,v))-mass*c[s] for s,t in enumerate(tar))
        raw[i]=d(q,B)/det;raw[j]=d(A,q)/det;raw[k]=mass-raw[i]-raw[j]
        if all(0<=w<=h for w,h in zip(raw,caps)):return raw
def solve(t,spec):
    import numpy as np
    from scipy.optimize import linprog
    V=pointset(t,spec);v=np.asarray(V,float);n=len(v);Vt=np.vstack([np.ones(n),v.T])
    from scipy.sparse import block_diag,eye,hstack,vstack,kron
    A=block_diag([Vt]*(n+1));b=np.r_[[1,0,0],np.c_[np.ones(n),-v/3].ravel()]
    B=hstack([-kron(np.ones((n,1)),eye(n)),eye(n*n)*.25])
    bounds=[(0,.25)]*n+[(0,0 if i==j else 10/27) for i in range(n) for j in range(n)]
    res=linprog(np.zeros(n*(n+1)),A_ub=B,b_ub=np.zeros(n*n),A_eq=A,b_eq=b,bounds=bounds,method='highs')
    if not res.success:return
    H=recover(V,[0,0],list(range(n)),res.x[:n],[F(1,4)]*n)
    if H is None:return
    raw=[H];cap=[min(4*h,F(10,27)) for h in H]
    for i,row in enumerate(res.x[n:].reshape(n,n)):
        w=recover(V,[-p/3 for p in V[i]],list(set(range(n))-{i}),row,cap)
        if w is None:return
        raw.append(w)
    raw=[[str(a) for a in r] for r in raw];verify(t,spec,raw);return raw
def run():
    import numpy as np
    targets=json.loads((R/'targets.json').read_text())
    known=json.loads((R/'shared-witnesses.json').read_text())
    params={(F(a,100),F(b,100)) for a,b in [(81,73),(65,61),(65,73),(57,61),(72,72),(77,77),(65,65),(57,69)]}
    dr=R.parent/'eleven-two-centroid'
    for f in ('all-arc-extra.json','template-full.json','twoarc-witnesses.json','long-arc-full.json','collapsed-arc-extra.json'):
        for item in json.loads((dr/f).read_text()).values():
            z=item.get('spec',item);params.add((F(z['t']),F(z['u'])))
    from twoarc import seq
    arcs={x:np.array([complex(*p) for p in seq(x)]) for pair in params for x in pair}
    p=np.array(list(itertools.combinations(range(12),2))).T
    out={}
    for k,t in targets.items():
        if k in known or list(R.glob(f'cert-{k}--1-*.gz')):continue
        ds=[0]
        for par in t:ds.append(ds[par]+1)
        fs=np.array(forms(t,-1))
        for arm in [i for i in range(1,12) if not t[i-1]]:
            lev=np.array(labels(t,arm));ab=np.abs(lev)
            if max(lev)-min(lev)<6:continue
            for a,b in sorted(params):
                V=np.where(lev>=0,arcs[a][ab],arcs[b][ab].conj())
                normal=1j*(V[p[0]]-V[p[1]]);normal=np.r_[normal,-normal,1,-1,1j,-1j]
                g=(normal[:,None].conj()*V[None,:]).real;ix=np.argsort(-g,axis=1)[:,:4]
                u,v,w,x=np.take_along_axis(g,ix,axis=1).T;r=np.arange(len(ix))
                s=(10*u+10*v+7*w)[:,None]+9*g
                for j,loss in enumerate((10*u-3*w-7*x,10*v-3*w-7*x,7*(w-x))):s[r,ix[:,j]]-=loss
                if s.min() < -1e-8:continue
                G=(V[:,None]*V.conj()).real
                if min(fs@np.array([G[i,j]*(1+(i!=j)) for i,j in pairs]))<-1e-8:continue
                spec=dict(t=str(a),u=str(b),arm=arm);raw=solve(t,spec)
                if raw:
                    out[k]=[spec,raw];tmp=R/'arcs.tmp';tmp.write_text(json.dumps(out,separators=(',',':')));tmp.replace(R/'arc-shared.json')
                    print('exact',k,max(ds),flush=True);break
            if k in out:break
if __name__=='__main__':run()
