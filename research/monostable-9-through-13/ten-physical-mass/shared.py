from physical import *
from itertools import combinations
def affine(v,y,ids,free):
    non=[i for i in ids if i not in free]
    b=[1-sum(y[i] for i in non)]+[-sum(y[i]*v[i][j] for i in non) for j in range(2)]
    return b
def solve3(v,f,tar):
    i,j,k=f;a,b,c=v[i],v[j],v[k];q,x,y=tar
    A=(a[0]-c[0],a[1]-c[1]);B=(b[0]-c[0],b[1]-c[1]);U=(x-q*c[0],y-q*c[1]);d=det(A,B)
    if not d:return None
    s,t=det(U,B)/d,det(A,U)/d;return s,t,q-s-t
def recover(v,target,ids,approx,caps,rounding):
    best=None
    for free in combinations(ids,3):
        ws=[F(0)]*10
        for i in ids:
            if i in free:continue
            if abs(approx[i])<1e-8:continue
            if abs(approx[i]-float(caps[i]))<1e-8:ws[i]=caps[i]
            else:ws[i]=F(round(approx[i]*rounding),rounding)
        b=affine(v,ws,ids,free);b[1]+=target[0];b[2]+=target[1];vals=solve3(v,free,b)
        if vals is None:continue
        for i,w in zip(free,vals):ws[i]=w
        if all(0<=ws[i]<=caps[i] for i in ids):return ws
    return None
def generate():
    import numpy as np
    from scipy.optimize import linprog
    out={}
    for key in PARAM:
        v=points(key);n,r=rows(key,list(range(10)),1);A=np.zeros((len(r),n));b=[]
        for j,(d,t) in enumerate(r):
            for i,z in d.items():A[j,i]=-z
            b.append(-t)
        rng=np.random.default_rng(key)
        for rep in range(250):
            q=linprog(rng.normal(size=n),A_ub=A,b_ub=b,bounds=(None,None),method='highs')
            if not q.success:continue
            H=recover(v,[0,0],list(range(10)),q.x[:10],[F(1,4)]*10,10**12)
            if H is None:continue
            caps=[min(F(10,27),4*w) for w in H];raw=[]
            for h in range(10):
                ids=[i for i in range(10) if i!=h];ans=linprog(rng.normal(size=9),A_eq=[[1]*9]+[[float(v[i][j]) for i in ids] for j in range(2)],b_eq=[1]+[float(-a/3) for a in v[h]],bounds=[(0,float(caps[i])) for i in ids],method='highs')
                if not ans.success:break
                z=dict(zip(ids,ans.x));w=recover(v,[-a/3 for a in v[h]],ids,z,caps,10**12)
                if w is None:break
                raw.append(w)
            if len(raw)==10:break
        else: print('failure',key,flush=True);continue
        out[str(key)]=[[str(w) for w in rr] for rr in [H,*raw]];print('found',key,rep,flush=True)
    (P/'shared.json').write_text(json.dumps(out))
def verify(key,record):
    w=[list(map(F,rec)) for rec in record];assert len(w)==11 and all(len(x)==10 for x in w);H=w[0];v=points(key)
    assert sum(H)==1 and all(0<=z<=F(1,4) for z in H) and all(sum(z*p[d] for z,p in zip(H,v))==0 for d in range(2))
    for h,s in enumerate(w[1:]):
        assert s[h]==0 and sum(s)==1 and all(0<=a<=min(F(10,27),4*b) for a,b in zip(s,H))
        assert all(3*sum(z*p[d] for z,p in zip(s,v))==-v[h][d] for d in range(2))
if __name__=='__main__':generate()
