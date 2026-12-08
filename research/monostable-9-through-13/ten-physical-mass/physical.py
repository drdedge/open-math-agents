from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json
P=Path(__file__).resolve().parent
TS=json.loads((P/'parents.json').read_text())
PARAM={349:(81,73),395:(65,61),431:(65,73),432:(57,61)}
def points(key):
    if isinstance(key,str):
        _,a=json.loads((P/'strict'/f'{key}.json').read_text());return [tuple(F(x,10**8) for x in p) for p in a]
    a,b=PARAM[key];p=TS[str(key)];depth=[0];arm=[0]
    for i,k in enumerate(p,1):depth.append(depth[k]+1);arm.append(arm[k] if k else i)
    out=[]
    for d,k in zip(depth,arm):
        t=F(a if k==1 else -b,100);x,y=1,0
        for _ in range(min(d,5)):x,y=(x-t*y)/(1+t*t),(t*x+y)/(1+t*t)
        out.append((F(x),F(y)))
    return out
def det(p,q):return p[0]*q[1]-p[1]*q[0]
def dot(p,q):return sum(x*y for x,y in zip(p,q))
def walls(v):
    pts=[set() for p in v]
    for i,j in combinations(range(len(v)),2):
        a,b=v[i],v[j];d=det(a,b)
        if not d:continue
        q=((b[1]-a[1])/d,(a[0]-b[0])/d);s=[1-dot(q,c) for c in v]
        if min(s)>=0:
            for k,x in enumerate(s):
                if x==0:pts[k].add(q)
    return pts
def rows(key,labels,mode,theta=None):
    v=points(key);W=walls(v);n=len(v);H={k:k for k in range(n)};mu={(h,k):n+i for i,(h,k) in enumerate((h,k) for h in labels for k in range(n) if h!=k)}
    R=[]
    def add(d,r):R.append((d,F(r)))
    def eq(d,r):add(d,r);add({j:-z for j,z in d.items()},-r)
    eq({k:1 for k in H},1)
    for z in range(2):eq({k:v[k][z] for k in H},0)
    for k in H:add({k:-1},-F(1,4))
    for h in labels:
        ks=[k for k in H if k!=h];eq({mu[h,k]:1 for k in ks},1)
        for z in range(2):eq({mu[h,k]:v[k][z] for k in ks},-v[h][z]/3)
        for k in H:
            if k==h:continue
            i=mu[h,k];add({i:-1},-F(10,27))
            if mode>=1:add({i:-1,k:4},0)
            if mode>=2 and W[k]:
                s=[1-dot(v[h],q) for q in W[k]]
                add({i:3,k:-max(s)},0);add({i:-3,k:8+min(s)},0)
            if mode>=3:
                # Lifted slice with concave range of normalized affine slacks.
                for t in (F(1,3),F(2,3)):
                    add({i:-(10+2*t)*(1-t),k:-(10+2*t)*4*t/3},-4)
    for i in range(n+len(mu)):add({i:1},0)
    return n+len(mu),R
def exact_check(key,labels,mode,proof):
    n,r=rows(key,labels,mode);a=[F(0)]*n;b=F(0)
    for j,z in proof:
        assert type(z)==int and z>0 and type(j)==int and 0<=j<len(r)
        d,t=r[j];b+=z*t
        for i,c in d.items():a[i]+=z*c
    # Each normalized weight lies in [0,1].
    resid=b-sum(max(x,0) for x in a)
    assert resid>0
    return float(resid)/sum(z for _,z in proof)
def run():
    import numpy as np
    from scipy.optimize import linprog
    for key in PARAM:
        for labs in ([0],list(range(10))):
            for mode in range(4):
                n,r=rows(key,labs,mode);A=np.zeros((len(r),n+1));b=np.zeros(len(r))
                for j,(d,t) in enumerate(r):
                    for i,c in d.items():A[j,i]=-c
                    A[j,-1]=-1;b[j]=-t
                res=linprog([0]*n+[1],A_ub=A,b_ub=b,bounds=[(None,None)]*n+[(0,None)],method='highs')
                print(key,len(labs),mode,res.fun,end=' ')
                if res.fun>1e-8:
                    w=[(i,round(-z*10**10)) for i,z in enumerate(res.ineqlin.marginals) if round(-z*10**10)>0]
                    print('exact',exact_check(key,labs,mode,w),len(w));(P/f'exclude-{key}-{len(labs)}-{mode}.json').write_text(json.dumps(w))
                    break
                print('')
if __name__=='__main__':run()
