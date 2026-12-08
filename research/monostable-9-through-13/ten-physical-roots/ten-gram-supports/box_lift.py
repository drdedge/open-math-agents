"""McCormick envelopes for products of bounded axial Gram entries and polar weights."""
from functools import cache
from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import isqrt,floor,ceil,gcd,lcm
from functools import reduce
from primitives import N,D,col,pairs,definite
from rules import paths,envelope,shape_rows
def clean(q):
    d=lcm(*(F(v).denominator for v in q.values()))
    out={i:int(v*d)for i,v in q.items()if v};g=reduce(gcd,out.values(),0)or 1
    return {i:v//g for i,v in out.items()}
def add(*terms):
    out={}
    for v,r in terms:
        for i,z in r.items():out[i]=out.get(i,0)+v*z
    return clean(out)
def coord(i):return {i:1}
@cache
def intervals(p,j):
    P=paths(p);A=[];T=[]
    for i,q in enumerate(P):
        if not i:A.append((F(1),F(1)));T.append(A[-1]);continue
        e=envelope(len(q)-1,len(P[j])-len(q)+1 if i in P[j] else 0)
        A.append(e[0,1]);T.append(e[1,0])
    lo,hi=A[j];A[j]=(lo,min(hi,F(-1,3)));A=[(max(l,lo),u)for l,u in A]
    A[0]=T[0]=(F(1),F(1));B={}
    arc=(0,F(1,8),F(1,4),F(347,1000),F(27,64),F(49,100),F(54,100),F(58,100),F(1))
    for k,q in enumerate(P):
        for i,s in enumerate(P[:k+1]):
            if i==0:B[i,k]=A[k];continue
            if i==k:B[i,k]=T[i];continue
            u=F(isqrt(ceil(T[k][1]*T[i][1]*10**8))+1,10000)
            l=-u
            if i in q:
                d=len(q)-len(s);l=max(l,-arc[d-1]*T[i][1])
                if d==1:l=max(l,T[k][0])
            if len(s)<len(q)-1:u=min(u,T[k][1])
            if len(q)<len(s)-1:u=min(u,T[i][1])
            B[i,k]=(l,u)
    return B

def build(p,j,labels,segments=None):
    base=shape_rows(p,j);rs=[{t:v*(1 if a==b else 2)for t,((a,b),v)in enumerate(zip(pairs,row))if v} for row in base];eq=[];b=intervals(p,j)
    if segments is not None:
        from optimized import tighten
        b=tighten(p,j,b,segments)
    c=F(10,27);X=coord(0);n=D;groups=[];weights={}
    if segments is not None:
        from rules import chords
        from primitives import sym,unit
        for q in range(N):
            f=[sym(unit[q],u) for u in unit]
            L=[b[tuple(sorted((q,k)))] for k in range(N)]
            for lo,hi in L:assert lo<=hi
            th=sorted({F(n,18)for n in range(-10,5)}|{a.limit_denominator(64)for a,z in L if a<0})
            for row in chords(f,L,sym(unit[0],unit[0]),th):
                rs.append({t:v*(1 if a==b else 2)for t,((a,b),v)in enumerate(zip(pairs,row))if v})
    source=list(labels)+([-1]if segments is not None else [])

    for h in source:
        assert -1<=h<N
        c=F(1,4) if h==-1 else F(10,27)
        ks=[k for k in range(N)if k!=h];mus={k:n+a for a,k in enumerate(ks)};n+=len(ks)
        weights[h]=mus
        eq.append(add(*[(1,coord(t))for t in mus.values()],(-1,X)))
        for k,t in mus.items():rs.extend((coord(t),add((c,X),(-1,coord(t)))))
        vs={k:[]for k in ks}
        for q in range(N):
            z={k:n+a for a,k in enumerate(ks)};n+=len(ks)
            target=[] if h<0 else [(1,coord(col(q,h)))]
            eq.append(add(*[(3,coord(t))for t in z.values()],*target))
            for k in ks:
                l,u=b[tuple(sorted((q,k)))];v=coord(z[k]);w=coord(mus[k]);x=coord(col(q,k))
                rs.extend((add((1,v),(-l,w)),add((u,w),(-1,v)),
                    add((1,v),(-c,x),(-u,w),(c*u,X)),add((c,x),(l,w),(-c*l,X),(-1,v))))
                vs[k].append(z[k])
        groups.append([(mus[k],vs[k])for k in ks])
    if segments is not None:
        lam=weights[-1];c=F(10,27)
        def mu(i,k):return {} if i==k else coord(weights[i][k])
        P=paths(p)
        for i in labels:
            for k in range(N):
                s=mu(i,k);l=coord(lam[k])
                rs.append(add((4,l),(-1,s)))
                for t in (F(1,3),F(2,3)):
                    rs.append(add((4,X),(-(10+2*t)*(1-t),s),(-(10+2*t)*4*t/3,l)))
        rays=[(0,0,1),(0,j,-1)]
        for i in range(1,N):
            if all(len(q)<len(P[i]) or i in q for q in P):rays.append((i,p[i-1],1))
        for a,k,sg in rays:
            A,B=b[tuple(sorted((a,k)))];lo,hi=(A,B)if sg==1 else (-B,-A)
            if lo<=0:continue
            for i in labels:
                A,B=b[tuple(sorted((a,i)))];u,v=(A,B)if sg==1 else (-B,-A)
                values=[1-x/y for x in (u,v) for y in (lo,hi)]
                l=max(0,min(values));h=min(4,max(values))
                rs.extend((add((3,mu(i,k)),(-l,coord(lam[k]))),add((8+h,coord(lam[k])),(-3,mu(i,k)))))
        if set(labels)==set(range(N)):
            edge={}
            for i in range(N):
                for k in range(i):
                    m=mu(i,k);v=mu(k,i);z=coord(n);edge[k,i]=n;n+=1
                    rs.extend((z, add((c,m),(-1,z)),add((c,v),(-1,z)),add((1,z),(-c,m),(-c,v),(c*c,X))))
            for i in range(N):eq.append(add(*[(3,coord(t)) for pair,t in edge.items()if i in pair],(-4,coord(lam[i]))))
    return n,eq,rs,groups

def check(p,j,labels,proof,segments=None):
    n,eq,rs,groups=build(p,j,labels,segments);acc=[0]*n
    for records,rows,positive in ((proof[0],eq,False),(proof[1],rs,True)):
        for idx,w in records:
            assert type(idx)==type(w)==int and 0<=idx<len(rows) and (not positive or w>0)
            for i,t in rows[idx].items():acc[i]+=w*t
    # nu_{qk}=mu_k X_qk and |X_qk|<=X00, sum_k mu_k=1 and mu_k<=10/27.
    # All auxiliaries in this homogeneous model use the physical scale X00.
    penalty=0
    for grp in groups:
        bounds=sorted([acc[i]+sum(abs(acc[v])for v in vs)for i,vs in grp],reverse=True)
        penalty+=10*bounds[0]+10*bounds[1]+7*bounds[2]
    assigned={i for grp in groups for k,vs in grp for i in (k,*vs)}
    penalty+=27*sum(abs(acc[i])for i in range(D,n)if i not in assigned)
    mat=[-27*v*(2 if a==b else 1)for v,(a,b)in zip(acc,pairs)]
    mat[0]-=2*penalty
    return definite(mat)
