"""Rational feasibility barriers for the coupled physical Gram relaxation."""
from focused import *
from cov import bigpd
def evalrow(row,x):return sum(v*x[k]for k,v in row.items())
def check(m,x):
    n,E,R,_,cones=m
    assert len(x)==n and all(type(q)==int for q in x)
    assert x[0]>0 and bigpd(x[:D],10)
    assert all(evalrow(row,x)==0 for row in E)
    assert all(evalrow(row,x)>=0 for row in R)
    for d,slots in cones:assert bigpd([evalrow(row,x)for row in slots],d)
def exact_round(p,j,ls,z,scale):
    import numpy as np
    x=(3*np.rint(np.asarray(z)*scale/3)).astype('int64').tolist();o=1
    for h in [-1,*ls]:
        ks=[k for k in range(10)if k!=h];block={k:D*(o+t)for t,k in enumerate(ks)};o+=len(ks)
        l,m=ks[-2:];L=block[l];M=block[m]
        for t in range(D):x[L+t]=x[t]-sum(x[block[k]+t]for k in ks if k!=l)
        r=[-(x[col(h,a)]//3 if h>=0 else 0)-sum(x[block[k]+col(a,k)]for k in ks)for a in range(10)]
        c=[0]*D
        for a in range(10):
            if a!=l:c[col(a,m)]=r[a]
        c[col(l,l)]=-r[l]
        for t,v in enumerate(c):x[L+t]-=v;x[M+t]+=v
    return x
def discover(m):
    import numpy as np,clarabel
    from scipy.sparse import coo_matrix,csc_matrix
    n,E,R,G,S=m;rr=[];cc=[];vv=[];b=[]
    def row(r,scale=1,rhs=0,slack=0):
        i=len(b);b.append(rhs)
        for k,v in r.items():rr.append(i);cc.append(k);vv.append(float(v/scale))
        if slack:rr.append(i);cc.append(n);vv.append(slack)
    for r in E:row(r)
    row({0:1},rhs=1)
    for r in R:row(r,-max(map(abs,r.values())),slack=1)
    cones=[clarabel.ZeroConeT(len(E)+1),clarabel.NonnegativeConeT(len(R))]
    for d,slots in [(10,[coord(t)for t in range(D)]),*S]:
        norm=max(abs(v)for r in slots for v in r.values());t=0
        for h in range(d):
            for a in range(h+1):
                row(slots[t],-norm/(1 if a==h else 2**.5),slack=int(a==h));t+=1
        cones.append(clarabel.PSDTriangleConeT(d))
    M=coo_matrix((vv,(rr,cc)),shape=(len(b),n+1)).tocsc()
    s=clarabel.DefaultSettings();s.verbose=False;s.max_threads=1
    z=clarabel.DefaultSolver(csc_matrix((n+1,n+1)),np.r_[np.zeros(n),-1],M,np.asarray(b,float),cones,s).solve()
    print(z.status,z.x[-1],flush=True)
    return z.x[:-1]
def main():
    t=int(sys.argv[2]);j=int(sys.argv[3]);ls=list(map(int,sys.argv[4]));p=trees[t]
    path=Path(__file__).with_name(f'physical-primal-{t}-{j}-{sys.argv[4]}.gz')
    m=model(p,j,ls)
    if path.exists():x=get(path);check(m,x);print(t,j,'verified',flush=True);return
    if sys.argv[1]=='check':raise ValueError(path)
    z=discover(m)
    for den in (10**9,10**12,10**15):
        x=exact_round(p,j,ls,z,den)
        try:check(m,x)
        except AssertionError:continue
        path.write_bytes(gzip.compress(json.dumps(x,separators=(',',':')).encode(),mtime=0));print(t,j,'EXACT physical primal',flush=True);return
if __name__=='__main__':main()
