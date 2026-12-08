from fractions import Fraction as F
from pathlib import Path
import sys,json
D=Path(__file__).resolve().parent
def rows(v, level):
    n=len(v); keys={}; constraints=[]
    def add(terms,b=0,eq=False):
        row={}
        for key,c in terms:
            j=keys.setdefault(key,len(keys));row[j]=row.get(j,0)+c
        row={j:c for j,c in row.items() if c}
        constraints.append((row,b))
        if eq: constraints.append(({j:-c for j,c in row.items()},-b))
    H=lambda i:('h',i)
    M=lambda i,j:('m',i,j)
    Z=lambda i,k,j:('p',*sorted(((i,k),(k,j))))
    cap=F(10,27)
    add([(H(j),1) for j in range(n)],1,True)
    for d in [0,1]:add([(H(j),v[j][d]) for j in range(n)],0,True)
    for i in range(n):
        add([(H(i),4)],1)
        add([(M(i,i),1)],0)
        add([(M(i,j),1) for j in range(n)],1,True)
        for d in [0,1]:add([(M(i,j),v[j][d]) for j in range(n)],-v[i][d]/3,True)
        for j in range(n):
            add([(M(i,j),1)],cap)
            add([(M(i,j),1),(H(j),-4)])
    if level:
        for i in range(n):
            for j in range(n):
                if level>=2 or i==j:
                    add([(Z(i,k,j),3) for k in range(n)]+[(M(i,j),1),(H(j),-4)],0,True)
                for k in range(n):
                    if level==1 and i!=j:continue
                    z=Z(i,k,j);a=M(i,k);b=M(k,j)
                    add([(z,1),(a,-cap)]);add([(z,1),(b,-cap)])
                    add([(z,-1),(a,cap),(b,cap)],cap*cap)
        if level>=3:
            for i in range(n):
                for k in range(n):
                    add([(Z(i,k,j),1) for j in range(n)]+[(M(i,k),-1)],0,True)
                    for d in [0,1]:add([(Z(i,k,j),v[j][d]) for j in range(n)]+[(M(i,k),v[k][d]/3)],0,True)
    return constraints,len(keys)
def discover(v,level):
    import numpy as np
    from scipy.sparse import coo_matrix
    from scipy.optimize import linprog
    rr,n=rows(v,level);ii=[];jj=[];xx=[]
    for i,(r,b) in enumerate(rr):
        for j,c in r.items():ii.append(i);jj.append(j);xx.append(float(c))
        ii.append(i);jj.append(n);xx.append(-1.)
    a=coo_matrix((xx,(ii,jj)),shape=(len(rr),n+1)).tocsr()
    sol=linprog([0.]*n+[1.],A_ub=a,b_ub=[float(b) for r,b in rr],bounds=[(0,1)]*(n+1),method='highs')
    assert sol.success
    if sol.fun<1e-8:return None
    w={i:round(-x*10**14) for i,x in enumerate(sol.ineqlin.marginals) if -x>1e-14}
    gap=check(v,level,w)
    return w if gap>0 else None
def check(v,level,w):
    rr,n=rows(v,level);s=[0]*n;b=0
    for i,c in w.items():
        assert type(c)is int and c>0
        row,rhs=rr[int(i)];b+=c*rhs
        for j,x in row.items():s[j]+=c*x
    return sum(min(z,0) for z in s)-b
def read():
    a=json.loads((D/'points.json').read_text());return {k:[tuple(map(F,p)) for p in v] for k,v in a.items()}
if __name__=='__main__':
    v=read()
    for k in sys.argv[1:]:
        for l in [0,1,2,3]:
            w=discover(v[k],l);print(k,l,'exclude' if w else 'pass',flush=True)
            if w:
                (D/f'proof-{k}-{l}.json').write_text(json.dumps(w));break
