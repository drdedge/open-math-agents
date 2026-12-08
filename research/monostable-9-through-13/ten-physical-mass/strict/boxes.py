"""Exact Gram interval obstructions for shared projected cone masses."""
from pathlib import Path
import sys,json
from functools import cache
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent))
sys.path.insert(0,str(D))
from physical import F,points,det,dot,walls,combinations,rows
from weak_tree import check as strict_weak

@cache
def sections(key,radius):
    v=points(key);assert v[0]==(1,0)
    pivot=max(range(1,10),key=lambda h:abs(v[h][1])/(1+abs(v[h][0])))
    a,b=v[pivot];errors=(radius,radius*(1+abs(a))/abs(b))
    W=walls(v);bounds=[[[] for _ in v] for _ in v]
    for i,j in combinations(range(10),2):
        p,q=v[i],v[j];d=det(p,q)
        if not d:continue
        u=((q[1]-p[1])/d,(p[0]-q[0])/d)
        if u not in W[i]:continue
        assert u in W[j]
        ex,ey=errors;dd=ex*(abs(p[1])+abs(q[1]))+ey*(abs(p[0])+abs(q[0]))+2*ex*ey
        if abs(d)<=dd:continue
        du=[(2*e+abs(x)*dd)/(abs(d)-dd) for x,e in zip(u,(ey,ex))]
        raw=[]
        for h,t in enumerate(v):
            slack=1-dot(t,u)
            ds=sum(e*abs(x)+(abs(c)+e)*dx for e,x,c,dx in zip(errors,u,t,du))
            raw.append((slack-ds,slack+ds))
        if any(lo<0 for h,(lo,hi) in enumerate(raw) if h not in (i,j)):continue
        for h,(lo,hi) in enumerate(raw):
            for k in (i,j):bounds[k][h].append((max(F(0),lo),min(F(4),hi)))
    return v,W,pivot,errors,bounds

def outer(key,labs,radius):
    v,W,piv,err,B=sections(key,radius);n,R=rows(key,labs,2);krow=0
    def relax(err_d=None,err_b=0):
        nonlocal krow
        r,b=R[krow];R[krow]=({k:c+(err_d.get(k,0) if err_d else 0) for k,c in r.items()},b-err_b);krow+=1
    def both(err_d=None,err_b=0):relax(err_d,err_b);relax(err_d,err_b)
    both()
    for e in err:both(dict.fromkeys(range(10),e))
    krow+=10
    for hpos,h in enumerate(labs):
        idx={k:10+9*hpos+i for i,k in enumerate(k for k in range(10) if k!=h)}
        both()
        for e in err:both(dict.fromkeys(idx.values(),e),e/3)
        for k,i in idx.items():
            krow+=2
            if W[k]:
                p=B[k][h];low=max((lo for lo,hi in p),default=0);high=min((hi for lo,hi in p),default=4)
                assert R[krow][0][i]==3 and R[krow+1][0][i]==-3
                R[krow]=({i:3,k:-low},F(0));R[krow+1]=({i:-3,k:8+high},F(0));krow+=2
    assert krow+n==len(R)
    return n,R,piv

def bound(key,labs,proof,radius):
    n,R,pivot=outer(key,labs,radius);c=[F(0)]*n;b=F(0)
    for idx,z in proof:
        assert type(z)==int and z>0 and type(idx)==int and 0<=idx<len(R)
        row,t=R[idx];b+=z*t
        for i,v in row.items():c[i]+=z*v
    # Every cone mass is at most 1/4 and every source coefficient at most 10/27.
    # Each normalized mass vector sums to one, so linear optimization on the
    # separate capped simplices is exact and sharper than independent boxes.
    cost=sum(sorted(c[:10],reverse=True)[:4])/4
    for j in range(len(labs)):
        top=sorted(c[10+9*j:19+9*j],reverse=True)
        cost+=(10*top[0]+10*top[1]+7*top[2])/27
    return (b-cost)/sum(z for _,z in proof),pivot

def replay():
    if not __debug__:raise RuntimeError('Run without -O.')
    db=json.loads((D/'boxes.json').read_text())
    for key,(src,rho,piv) in db.items():
        p,A=json.loads((D/f'{key}.json').read_text());strict_weak(p,A)
        proofs=json.loads((D/f'proof-{key}.json').read_text());s=src.split(',');q,pivot=bound(key,list(map(int,s)),proofs[src],F(rho))
        assert q>0 and piv==pivot
        print(key,'sources',src,'Gram row pair',0,piv,'radius',rho,'normalized exact gap',float(q))
if __name__=='__main__':replay()
