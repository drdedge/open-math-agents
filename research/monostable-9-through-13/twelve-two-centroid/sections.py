from fractions import Fraction as F
from itertools import combinations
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
def rows(v,labels,mode):
    W=walls(v);n=len(v);H={k:k for k in range(n)};mu={(h,k):n+i for i,(h,k) in enumerate((h,k) for h in labels for k in range(n) if h!=k)}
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
def exact_check(v,labels,mode,proof):
    n,r=rows(v,labels,mode);a=[F(0)]*n;b=F(0)
    for j,z in proof:
        assert type(z)==int and z>0 and type(j)==int and 0<=j<len(r)
        d,t=r[j];b+=z*t
        for i,c in d.items():a[i]+=z*c
    # Each normalized weight lies in [0,1].
    resid=b-sum(max(x,0) for x in a)
    assert resid>0
    return float(resid)/sum(z for _,z in proof)
