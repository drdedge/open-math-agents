"""Exact Farkas exclusions of fixed polar controls from shared facet-foot constraints."""
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations
import json,gzip,sys
here=Path(__file__).resolve().parent;root=here.parent
by_parents=json.loads((root/'ten-centroid/targets.json').read_bytes())
allowed=set(map(tuple,json.loads((here/'targets.json').read_bytes()).values()))
def points(i):
    path=root/'ten-physical-mass/strict'/f'{i}.json'
    par,a=json.loads(path.read_bytes())
    assert tuple(par)==tuple(by_parents[str(i)])
    return [tuple(F(v,10**8)for v in row)for row in a]
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def inv(a):
    n=len(a);m=[[*row,*[int(i==j)for j in range(n)]]for i,row in enumerate(a)]
    for k in range(n):
        u=next((t for t in range(k,n)if m[t][k]),None)
        if u is None:return
        m[k],m[u]=m[u],m[k];m[k]=[F(v)/m[k][k]for v in m[k]]
        for t in range(n):
            if t!=k:m[t]=[x-m[t][k]*y for x,y in zip(m[t],m[k])]
    return [row[n:]for row in m]
def rows(i,mode):
    a=points(i);N=len(a);d=len(a[0]);M={}
    for k in range(N):M[-1,k]=k
    for h in range(N):
        for k in range(N):
            if k!=h:M[h,k]=len(M)
    R=[]
    def row(terms,b=0,both=False):
        rr={}
        for v,h,k in terms:
            if (h,k) in M:
                ix=M[h,k];rr[ix]=rr.get(ix,0)+v
        rr={k:v for k,v in rr.items()if v};R.append((rr,b))
        if both:R.append(({k:-v for k,v in rr.items()},-b))
    for h in range(-1,N):
        row([(1,h,k)for k in range(N)],1,True)
        if mode=='axis':
            t=[dot(a[0],u)for u in a]
            row([(3*t[k],h,k)for k in range(N)],0 if h<0 else -t[h],True)
        else:
            for t in range(d):row([(3*a[k][t],h,k)for k in range(N)],0 if h<0 else -a[h][t],True)
        for k in range(N):
            if k==h:continue
            row([(1,h,k)]);row([(-1,h,k)],-F(1,4)if h<0 else -F(10,27))
            if h>=0:
                row([(4,-1,k),(-1,h,k)])
                row([(-25,-1,k),(-25,h,k)],-16)
    for sg in (1,-1):
        vals=[sg*dot(a[0],v)for v in a];D=max(vals);assert D>0
        for k,z in enumerate(vals):
            if z!=D:continue
            for h,g in enumerate(vals):
                row([(3*D,h,k),(g-D,-1,k)])
                row([(-3*D,h,k),(9*D-g,-1,k)])
    if mode=='affine':
        for basis in combinations(range(N),d):
            T=inv([a[t]for t in basis])
            if T is not None:break
        assert T is not None
        for h in range(N):
            if h in basis:continue
            cs=[sum(a[h][t]*T[t][q]for t in range(d))for q in range(d)]
            for k in range(N):
                row([(1-sum(cs),-1,k),(-1,h,k),*[(c,t,k)for t,c in zip(basis,cs)]],0,True)
    return len(M),R
def replay(i,mode,z):
    n,R=rows(i,mode);rhs=F(0);acc=[F(0)]*n
    for t,v in z:
        assert type(t)==type(v)==int and 0<=t<len(R)and v>0
        rr,b=R[t];den=F(max([F(1),abs(b),*map(abs,rr.values())]));rhs+=v*b/den
        for q,c in rr.items():acc[q]+=v*c/den
    # All weights have magnitude at most one.
    return rhs>sum(max(F(0),f)for f in acc)
def find(i,mode):
    import numpy as np
    from scipy.optimize import linprog
    n,R=rows(i,mode);A=np.zeros((len(R),n+1));b=np.zeros(len(R))
    for q,(r,s)in enumerate(R):
        den=max([F(1),abs(s),*map(abs,r.values())]);b[q]=-s/den;A[q,-1]=-1
        for j,c in r.items():A[q,j]=-c/den
    z=linprog([0]*n+[1],A_ub=A,b_ub=b,bounds=[(None,None)]*n+[(0,None)],method='highs')
    if not z.success or z.fun<1e-9:return
    for sz in (10**8,10**11,10**14):
        w=[(q,round(-v*sz))for q,v in enumerate(z.ineqlin.marginals)if round(-v*sz)>0]
        if replay(i,mode,w):return w
if __name__=='__main__':
    p=here/'control-duals.gz';db=json.loads(gzip.decompress(p.read_bytes()))if p.exists()else{}
    for fp in sorted((root/'ten-physical-mass/strict').glob('*.json')):
        if not fp.stem.isdigit():continue
        i=int(fp.stem)
        if tuple(by_parents[str(i)]) not in allowed:continue
        if str(i)in db:
            mode,z=db[str(i)];assert replay(i,mode,z);continue
        if sys.argv[1]=='check':continue
        for mode in ['foot','affine']:
            z=find(i,mode)
            if z:
                db[str(i)]=[mode,z];p.write_bytes(gzip.compress(json.dumps(db,separators=(',',':')).encode(),mtime=0))
                print(i,mode,len(z),flush=True);break
    print('exact controls',len(db),flush=True)
