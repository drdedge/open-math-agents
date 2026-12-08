"""Joint first facet moments and volume covariance including the supported foot penalties."""
from foot import *
import foot
from verify import marked,covered
from primitives import definite
def col(a,b):return max(a,b)*(max(a,b)+1)//2+min(a,b)
def raw(*terms):
    d={}
    for v,f in terms:
        for k,c in f.items():d[k]=d.get(k,0)+v*c
    return {k:c for k,c in d.items()if c}
def build(p,j,segments):
    ls=list(range(10));n,E,R,G=foot.model(p,j,ls,segments)
    b=tighten(p,j,B.intervals(p,j),segments)
    M,Y,rays=[foot.metadata[k]for k in ('M','Y','rays')]
    X=coord(0);ko=n;n+=D
    def wt(i,k):return coord(M[i,k]) if (i,k)in M else {}
    def weighted(i,k,a,h):
        if (i,k)not in M:return {}
        t=col(a,h)
        return wt(i,k) if t==0 else coord(Y[i,k,t])
    def K(i,k):return coord(ko+col(i,k))
    for i in range(10):
        R.extend((add((9,K(i,i)),(-1,X)),add((1,X),(-1,K(i,i)))))
        for h in range(i):
            R.append(add((9,K(i,h)),(5,X)))
            for a,k in ((i,h),(h,i)):R.append(add((19,X),(-9,K(i,h)),(-60,wt(a,k))))
    unique={}
    for a,k,s in rays:unique.setdefault(k,(a,s))
    sel=list(unique)
    def ub(a,k,s):
        l,u=b[min(a,k),max(a,k)];return F(ceil(1000*(u if s==1 else -l)),1000)
    def cell(a0,a1):
        a,c=sorted((a0,a1))
        if c<10:return K(a,c)
        if a<10 and c<20:return raw((1,wt(-1,c-10)),(-1,wt(a,c-10)))
        if c<20:return wt(-1,a-10)if a==c else {}
        k=sel[c-20];w,s=unique[k]
        if a<10:return raw((s,weighted(-1,k,w,a)),(-s,weighted(-1,k,w,k)),(s,weighted(a,k,w,k)))
        if a==c:return raw((8*ub(w,k,s)**2,wt(-1,k)))
        return {}
    def packed(d,f):return (d,[f(a,c)for c in range(d)for a in range(c+1)])
    cones=[packed(20+len(sel),cell)]
    for a,k,s in rays:
        U=ub(a,k,s)
        if U<=0:continue
        def apex(i,h):
            if h<10:return raw((9,K(i,h)))
            if i==10:return raw((U**2,X))
            return coord(col(a,i))
        cones.append(packed(11,apex))
    return n,E,R,G,cones
from math import ceil
def bigpd(v,n):
    m=[[v[col(a,b)]for a in range(n)]for b in range(n)];prev=1
    for k in range(n):
        pivot=m[k][k]
        if pivot<=0:return False
        for i in range(k+1,n):
            for j in range(i,n):
                q,r=divmod(pivot*m[i][j]-m[i][k]*m[k][j],prev);assert r==0
                m[i][j]=m[j][i]=q
        prev=pivot
    return True
def certify(model,z):
    n,E,R,G,cones=model;acc=[0]*n
    for records,seq,positive in ((z[0],E,False),(z[1],R,True)):
        for t,v in records:
            assert type(t)==type(v)==int and 0<=t<len(seq)and(not positive or v>0)
            for k,c in seq[t].items():acc[k]+=v*c
    for t,M in z[2]:
        assert type(t)==int and 0<=t<len(cones)
        d,slots=cones[t];assert len(M)==len(slots) and all(type(x)==int for x in M)and bigpd(M,d)
        for b0 in range(d):
            for a in range(b0+1):
                pos=col(a,b0);v=M[pos]*(1+(a!=b0))
                for k,c in slots[pos].items():acc[k]+=v*c
    pen=0
    for grp in G:
        vs=sorted([acc[k]+sum(abs(acc[q])for q in es)for k,es in grp],reverse=True)
        pen+=10*vs[0]+10*vs[1]+7*vs[2]
    used={i for grp in G for k,vs in grp for i in (k,*vs)}
    pen+=27*sum(abs(acc[i])for i in range(D,n)if i not in used)
    W=[-27*q*(2 if a==b else 1)for q,(a,b)in zip(acc,pairs)];W[0]-=2*pen
    from math import lcm
    d=lcm(*(F(x).denominator for x in W))
    return definite([int(q*d) for q in W])
def search(model):
    import numpy as np,clarabel
    from scipy.sparse import coo_matrix,csc_matrix
    n,E,R,G,blocks=model;trace={t:1 for t,(a,b)in enumerate(pairs)if a==b}
    rr=[];cc=[];vv=[];b=[];norm=[]
    def row(r,sg,scale=1,be=0):
        i=len(b);b.append(be)
        for k,v in r.items():rr.append(i);cc.append(k);vv.append(float(sg*v/scale))
    for seq,sg in ((E,1),([trace],1),(R,-1)):
        for r in seq:
            scale=max(1,max(map(abs,r.values()),default=1));norm.append(scale);row(r,sg,scale,int(r is trace))
    C=[clarabel.ZeroConeT(len(E)+1),clarabel.NonnegativeConeT(len(R)),clarabel.PSDTriangleConeT(10)]
    for t,(a,h)in enumerate(pairs):row(coord(t),-1 if a==h else -2**.5)
    off=len(b)
    for d,slots in blocks:
        for h in range(d):
            for a in range(h+1):row(slots[col(a,h)],-1 if a==h else -2**.5)
        C.append(clarabel.PSDTriangleConeT(d))
    A=coo_matrix((vv,(rr,cc)),shape=(len(b),n)).tocsc()
    s=clarabel.DefaultSettings();s.max_threads=1;s.verbose=False;s.max_iter=120
    z=clarabel.DefaultSolver(csc_matrix((n,n)),np.zeros(n),A,np.array(b,dtype=float),C,s).solve()
    print(z.status,round(z.solve_time,2),end=' ',flush=True)
    if str(z.status)in ('Solved','AlmostSolved'):return
    for scale in (10**7,10**10,10**13,10**16):
        result=[[],[],[]]
        for kind,start,seq,sg in ((0,0,E,-1),(1,len(E)+1,R,1)):
            for t in range(len(seq)):
                w=round(scale*sg*z.z[start+t]/norm[start+t]);w=max(w,0)if kind else w
                if w:result[kind].append((t,w))
        idx=off
        for t,(d,slots)in enumerate(blocks):
            M=np.zeros((d,d))
            for h in range(d):
                for a in range(h+1):
                    M[a,h]=M[h,a]=z.z[idx]/(1 if a==h else 2**.5);idx+=1
            if np.max(np.abs(M))*scale<1:continue
            shift=ceil(max(0,-scale*np.linalg.eigvalsh(M)[0]))+d+1
            result[2].append((t,[round(scale*M[a,h])+(shift if a==h else 0)for h in range(d)for a in range(h+1)]))
        if certify(model,result):return result
def run(check,ids):
    for t in ids:
        p=trees[t];assert p in allowed;s=Path(__file__).with_name(f'cov-{t}.gz');db=get(s)if s.exists()else{}
        seen=set();closed=[]
        for j,path in enumerate(B.paths(p)):
            sig=marked(p,j)
            if sig in seen or len(path)<=4:continue
            seen.add(sig);r=source/'ranges'/f'{t}-{j}.gz';segments=get(r)if r.exists()else[]
            if check and str(j)not in db:continue
            m=build(p,j,segments)
            if str(j)in db:assert certify(m,db[str(j)]);closed.append(j);continue
            print(t,j,end=' ',flush=True);z=search(m);print('EXACT'if z else 'open',flush=True)
            if z:db[str(j)]=z;s.write_bytes(gzip.compress(json.dumps(db,separators=(',',':')).encode(),mtime=0));closed.append(j)
        print(t,'closed',closed,'FULL' if covered(p,closed)else '',flush=True)
if __name__=='__main__':run(sys.argv[1]=='check',list(map(int,sys.argv[2:]))or [t for t in trees if trees[t]in allowed])
