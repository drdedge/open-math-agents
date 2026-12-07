import numpy as np, sys, math, importlib.util, json, time
from fractions import Fraction as Q
from itertools import combinations
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from pathlib import Path
import base_gram as replay
tri=[(i,j) for i in range(8) for j in range(i,8)]
nt=len(tri)
pairs={ij:i for i,ij in enumerate(tri)}
def pack(M):
    return {i:int(M[a,b])*(1 if a==b else 2) for i,(a,b) in enumerate(tri) if M[a,b]}
def cleaner(r):
    div=math.gcd(*[abs(x)for x in r.values()]) or 1
    return {i:v//div for i,v in r.items() if v}
def dot(c,d):
    return {(nt*k+j):v*t for k,v in c.items() for j,t in d.items() if v*t}
def t(v):return dict(v)
def oldforms(parents,branches):
    Fs=replay.initial(list(parents))
    for i,j in branches:Fs.append(replay.twice(replay.E[0],replay.sub(replay.s(-1,replay.E[i]),replay.s(3,replay.E[j]))))
    return [cleaner(pack(np.asarray(F,dtype=object))) for F in Fs]

def experiment(idx,branches,first=True,full=False,rounds=10,log=True):
    assert idx==108
    parents=(0,0,1,3,4,5,6)
    fs=oldforms(parents,branches)
    # X, then Wk=3wkX, then U0i and Uii, optionally Uij .
    keys=[('X',)]+[(k,0,0)for k in range(8)]
    ijs=[(0,i)for i in range(1,9)] if first else []
    if name.startswith('f'):
        if name not in ['first','full']:
            xs=list(map(int,name[1:]))
            ijs=[(0,i+1)for i in xs]+[(i+1,i+1)for i in xs]
    if full:ijs+=[(i,j)for i in range(1,9) for j in range(i,9)]
    for i,j in ijs:
        keys.extend((k,i,j)for k in range(8)if k+1 not in (i,j))
    high=strong+1
    omissions=[(incident,23,11)]
    omissions.extend(((second,11,4),(third,11,4)))
    keys.extend(("coefficient",b)for b in (incident,second,third))
    for b,num,den in omissions:
        outside=[k for k in range(8) if k not in (strong,b)]
        keys.extend(('omission',b,k) for k in outside)
    for b,_,_ in omissions:
        keys.extend(("ty",b,k) for k in range(8) if k!=strong)
        keys.extend(("tm",b,k) for k in range(8) if k not in (strong,b))
    K={k:i for i,k in enumerate(keys)}
    nv=nt*len(keys)
    eq=[];R=[]
    pos=[{0:1}]
    def var(k,i,j):
        u=K.get((k,i,j))
        return {} if u is None else {u:1}
    def add(*ws):
        r={}
        for w,v in ws:
            for u,z in v.items():r[u]=r.get(u,0)+w*z
        return {u:z for u,z in r.items()if z}
    def total(i,j):return add(*[(1,var(k,i,j))for k in range(8)])
    identities=[add((1,total(0,0)),(-3,{0:1}))]
    for k in range(8):
        m=var(k,0,0)
        pos+=[m,add((3,{0:1}),(-4,m))]
    for i,j in ijs:
        if i==0:identities.append(add((1,total(i,j)),(-3,{0:1})))
        if i==j:pos.append(add((6,{0:1}),(-1,total(i,i))))
        for k in range(8):
            z=var(k,i,j)
            if not z:continue
            pos.append(z)
            m=var(k,0,0)
            if i==0:pos.append(add((4,m),(-1,z)))
            else:
                pos.append(add((4,var(k,0,i)),(-1,z)))
                if i!=j:pos.append(add((4,var(k,0,j)),(-1,z)))
                pos.append(add((16,m),(-4,var(k,0,i)),(-4,var(k,0,j)),(1,z)))
    pos.append(add((128,total(high,high)),(-707,{0:1})))
    supports=(incident,second,third)
    alpha=[{K['coefficient',b]:1}for b in supports]
    cone=add(*[(1,h)for h in alpha])
    pos.extend(alpha)
    pos.extend((add((4,cone),(-11,{0:1})),add((3,{0:1}),(-1,cone)),add((1,total(high,high)),(-2,cone)),add((128,total(high,high)),(-232,cone),(-69,{0:1}))))
    for a in range(8):
        T={pairs[tuple(sorted((a,strong)))]:1}
        for k,h in zip(supports,alpha):
            T.update(dot(h,{pairs[tuple(sorted((a,k)))]:1}))
        eq.append(T)
    for b,num,den in omissions:
        outside=[k for k in range(8) if k not in (strong,b)]
        omission={K['omission',b,k]:1 for k in outside}
        pos.extend({j:1} for j in omission)
        pos.append(add((num,{0:1}),(-den,omission)))
        pos.append(add((4,omission),(-7,{0:1})))
        pos.append(add((1,omission),(-1,cone),(1,{0:1})))
        pos.append(add((11,{0:1}),(-3,cone),(-1,omission)))
        if b==incident:pos.append(add((34,{0:1}),(-4,cone),(-11,omission)))
        for a in range(8):
            T={}
            for k in outside:
                T.update(dot({K['omission',b,k]:1},{pairs[tuple(sorted((a,k)))]:1}))
            for k in (strong,b):
                j=pairs[tuple(sorted((a,k)))]
                T[j]=T.get(j,0)+1
            eq.append(T)
    # All three omitted facet coefficients are the actual mixed face moments.
    def mix(b,k):
        return {} if k in (strong,b) else {K['omission',b,k]:1}
    def extra(tag,b,k):
        slot=K.get((tag,b,k))
        return {slot:1}if slot is not None else {}
    for j,(b,_,_) in enumerate(omissions):
        z0=[extra('ty',b,k)for k in range(8)]
        z1=[extra('tm',b,k)for k in range(8)]
        M=add(*[(1,z)for z in z1])
        identities.append(add(*[(1,z)for z in z0],(-3,alpha[j])))
        pos.append(add((4,M),(-7,alpha[j])))
        pos.append(add((23 if j==0 else 11,alpha[j]),(-11 if j==0 else -4,M)))
        for k,(u,v) in enumerate(zip(z0,z1)):
            y=var(k,0,high);m=mix(b,k)
            if not u:continue
            pos.extend((u,add((3,y),(-1,u))))
            if v:pos.extend((v,add((3,m),(-1,v)),add((4,u),(-1,v)),add((12,y),(-3,m),(-4,u),(1,v))))
        for ab in range(8):
            for vec,qdirs in ((z0,[strong]),(z1,[strong,b])):
                T={}
                for k,u in enumerate(vec):
                    T.update(dot(u,{pairs[tuple(sorted((ab,k)))]:1}))
                for k in qdirs:
                    T.update(dot(alpha[j],{pairs[tuple(sorted((ab,k)))]:1}))
                eq.append(T)
    for k in range(8):
        y=var(k,0,high);z=var(k,high,high)
        if not y:continue
        u=add(*[(1,extra('ty',b,k)) for b in supports])
        v=add(*[(1,extra('tm',b,k)) for b in supports])
        identities.append(add((1,v),(-1,u),(-1,y),(1,z)))
        pos.extend((add((4,u),(-11,y)),add((3,y),(-1,u))))
    intervals=[(0,3) for k in supports]
    if branchmask>=0:
        # Pick one of four half-size triangles covering barycentric weight simplex.
        intervals=[(0,3) if branchmask==i else (0,2)for i,k in enumerate(supports)]
        if branchmask<3:intervals[branchmask]=(1,3)
    for j,(lo,hi) in enumerate(intervals):
        if lo:pos.append(add((1,alpha[j]),(-lo,{0:1})))
        if hi<3:pos.append(add((hi,{0:1}),(-1,alpha[j])))
    for k in range(8):
        m=var(k,0,0); y=var(k,0,high); z=var(k,high,high)
        terms=[mix(b,k)for b in supports]
        for g in terms:
            if g:pos.append(add((4,y),(-1,g)))
        if y:
            pos.append(add((4,y),(-1,z),*[(-l,g) for (l,h),g in zip(intervals,terms)]))
            pos.append(add((-15,y),(4,z),*[(4*h,g) for (l,h),g in zip(intervals,terms)]))
        if k in supports:
            pos.append(add((4,y),(-5,m)))
            pos.append(add((8,z),(-15,y)))
            for b,mu in zip(supports,terms):
                if not mu:continue
                s=var(k,0,b+1)
                if s:pos.append(add((16,mu),(-15,s)))
    pos=[dict(h)for h in {tuple(sorted(x.items()))for x in pos if x}]
    for h in identities:
        eq.extend(dot(h,{t:1}) for t in range(nt))
    for i,j in [(0,0),*ijs]:
        for a in range(8):
            T={}
            for k in range(8):
                Z=var(k,i,j)
                T.update(dot(Z,{pairs[tuple(sorted((a,k)))]:1}))
            for s in (i,j):
                if s:
                    u=pairs[tuple(sorted((a,s-1)))]
                    T[u]=T.get(u,0)+1
            eq.append(T)
    def new(r):
        q=cleaner(r)
        if q:R.append(q)
    for h in pos:
        for F in fs:new(dot(h,F))
        for a in range(8):new(dot(h,{pairs[a,a]:1}))
    def sparse(A):
        r=[];c=[];v=[]
        for i,vec in enumerate(A):
            den=max(abs(x)for x in vec.values())
            for j,x in vec.items():r.append(i);c.append(j);v.append(x/den)
        return coo_matrix((v,(r,c)),shape=(len(A),nv)).tocsr()
    E=sparse(eq)
    from scipy.sparse import csc_matrix,vstack
    from sys import path
    pass  # Uses the installed Clarabel package.
    import clarabel
    H=sparse(R);eq_extra=coo_matrix(([1.],([0],[0])),shape=(1,nv))
    Ps=[]
    for h in pos:
        rr=[];cc=[];vv=[]
        for t,(a,b) in enumerate(tri):
            j=b*(b+1)//2+a
            for kk,vh in h.items():rr.append(j);cc.append(kk*nt+t);vv.append(-vh*(math.sqrt(2)if a!=b else 1))
        Ps.append(coo_matrix((vv,(rr,cc)),shape=(nt,nv)))
    A=vstack([E,eq_extra,-H,*Ps],format='csc')
    b=np.r_[np.zeros(E.shape[0]),1.,np.zeros(H.shape[0]+nt*len(pos))]
    cones=[clarabel.ZeroConeT(E.shape[0]+1),clarabel.NonnegativeConeT(H.shape[0]),*[clarabel.PSDTriangleConeT(8)for h in pos]]
    st=clarabel.DefaultSettings();st.verbose=False;st.max_threads=1;st.max_iter=120
    sol=clarabel.DefaultSolver(csc_matrix((nv,nv)),np.zeros(nv),A,b,cones,st).solve()
    print('SDP',idx,branches,name,sol.status,sol.iterations,round(sol.solve_time,4),flush=True)
    if str(sol.status)in ('Solved','AlmostSolved'):
        X0=np.zeros((8,8))
        for i,(a,b) in enumerate(tri):X0[a,b]=X0[b,a]=sol.x[i]
        print('candidate spectrum',np.linalg.eigvalsh(X0),flush=True)
        cp=Path(f'/tmp/astra-analytic-barycouple-cand-{strong}-{incident}-{branches[0][1] if branches else -1}.json')
        cp.write_text(json.dumps(X0.tolist()))
        return 'feas'
    # The semidefinite dual blocks supply supporting rank-one cuts. Their
    # validity needs only integer directions, independent of solver status.
    Y=sol.z[E.shape[0]+1+H.shape[0]:]
    # Recover a dual ray directly. Its residual is independently checked
    # under |lifted Gram entries|<=12, with X00 exactly 1.
    proofrows=[]
    z=np.asarray(sol.z)
    for es,ys in [(eq,-z[:len(eq)]),(R,z[len(eq)+1:len(eq)+1+len(R)])]:
        for row,y in zip(es,ys,strict=True):
            w=y/max(abs(v)for v in row.values())
            if es is R:w=max(0,w)
            if w:proofrows.append((w,row))
    for jj,h in enumerate(pos):
        T=np.zeros((8,8))
        for a,c in tri:
            T[a,c]=T[c,a]=Y[jj*nt+c*(c+1)//2+a]/(math.sqrt(2)if a!=c else 1)
        ev,V=np.linalg.eigh(T)
        for k in np.flatnonzero(ev>0):
            c=np.rint(100000*V[:,k]).astype(int)
            new(dot(h,pack(np.outer(c,c))))
            length=10**14
            cq=[int(round(float(u)*length)) for u in V[:,k]]
            r=dot(h,pack(np.outer(np.array(cq,dtype=object),np.array(cq,dtype=object))))
            div=math.gcd(*r.values())
            proofrows.append((ev[k]*div/length**2,cleaner(r)))
    for cutoff in (1e-7,1e-10,0):
        den=10**55;resid=[0]*nv;pr=[]
        for y,r in proofrows:
            if abs(y)*max(abs(t)for t in r.values())<=cutoff:continue
            w=int(round(y*den))
            if w:
                pr.append((w,r))
                for k,t in r.items():resid[k]+=w*t
        if resid[0]+12*sum(map(abs,resid[1:]))<0:
            print('EXACT SDP',idx,branches,len(pr),flush=True)
            return {'tree':idx,'anchors':branches,'strong':strong,'incident':incident,'second':second,'third':third,'mask':branchmask,'omission_lower':True,'variables':keys,'dual':pr,'residual':resid}
    print('direct dual components',resid[0]/den,sum(map(abs,resid[1:]))/den,z[len(eq)],max(abs(z)),sol.r_dual,flush=True)
    print('direct dual gap',(-resid[0]-12*sum(map(abs,resid[1:])))/den,flush=True)
    if name.endswith("stop"):return None
    return None
if __name__=='__main__':
    import warnings
    warnings.filterwarnings('ignore',message='Unrecognized options')
    idx=int(sys.argv[1]); name=sys.argv[2]
    strong=int(sys.argv[3]); incident=int(sys.argv[4]); j=-1
    second,third=map(int,sys.argv[5:7])
    for branchmask in map(int,sys.argv[7:]):
        d=experiment(idx,[] if j<0 else [(0,j)],first=name in ('first','full'),full=name=='full',rounds=50)
        if isinstance(d,dict):Path(f'/tmp/astra-analytic-barycouple-{idx}-{name}-{strong}-{incident}-{second}-{third}-{branchmask}.json').write_text(json.dumps(d))
