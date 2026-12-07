import numpy as np, sys, math, importlib.util, json, time
from fractions import Fraction as Q
from itertools import combinations
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from pathlib import Path
from gram_base import TREES,rows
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

def experiment(idx,branches,first=True,full=False,rounds=10,log=True):
    parents=TREES[idx]
    fs=rows(parents,branches,ordered=True,minimize=True)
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
    import os
    hi=int(os.environ['ASTRA_HIGH']);deg=int(os.environ.get('ASTRA_POWER','4'))
    keys.extend(('power',k,l)for k in range(8)if k!=hi for l in range(3,deg+1))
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
    for i,j in ijs:
        if i!=j:continue
        pos.append(add((3,total(i,i)),(-10,{0:1})))
        for k in range(8):
            if k+1==i:continue
            for t in (1,2,3):
                pos.append(add((1,var(k,i,i)),(-2*t,var(k,0,i)),(t*t,var(k,0,0))))
    # Scaled slack u=(1-a.Y)/4 has [0,1] range. P(k,d) is
    # 3w_k E_k[u**d]. The radial density of P about 0 is 3t**2.
    from math import comb,factorial
    def power(k,l):
        if l==0:return var(k,0,0)
        if k==hi:return {}
        if l==1:return add((Q(1,4),var(k,0,hi+1)))
        if l==2:return add((Q(1,16),var(k,hi+1,hi+1)))
        return {K['power',k,l]:1}
    def integral(row):
        den=math.lcm(*[Q(v).denominator for v in row.values()])
        return {j:int(den*v)for j,v in row.items() if v}
    pos.append(add((128,total(hi+1,hi+1)),(-707,{0:1})))
    for k in range(8):
        if k==hi:continue
        for d in range(deg+1):
            pos.append(integral(add(*[((-1)**b*comb(deg-d,b),power(k,d+b))for b in range(deg-d+1)])))
        for d in range(deg-1):
            for t in (Q(1,4),Q(1,2),Q(3,4)):
                terms=[]
                for b in range(deg-1-d):
                    c=(-1)**b*comb(deg-2-d,b)
                    terms.extend((c*v,power(k,d+b+e))for e,v in enumerate((t*t,-2*t,1)))
                pos.append(integral(add(*terms)))
    for l in range(3,deg+1):
        q=l-1
        interior=[]
        for d in range(q+1):
            coef=Q(l,4)*Q(comb(q,d)*factorial(d+2)*factorial(q-d),4**(q-d)*factorial(q+3))
            interior.extend((coef,power(k,d))for k in range(8))
        Z=add(*interior)
        for a in range(8):
            eq.append(integral(add((1,dot(Z,{pairs[min(a,hi),max(a,hi)]:1})),*[(1,dot(power(k,l),{pairs[min(a,k),max(a,k)]:1})) for k in range(8)])))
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
        np.savez('candidate-%s-%s-%s.npz'%(idx,name,branches[-1][-1]),xs=np.asarray(sol.x).reshape(len(keys),nt))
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
            return {'tree':idx,'anchors':branches,'variables':keys,'dual':pr,'residual':resid}
    print('direct dual components',resid[0]/den,sum(map(abs,resid[1:]))/den,z[len(eq)],max(abs(z)),sol.r_dual,flush=True)
    print('direct dual gap',(-resid[0]-12*sum(map(abs,resid[1:])))/den,flush=True)
    if name.endswith("stop"):return None
    return None
    for rep in range(rounds):
        H=sparse(R)
        ans=linprog([-1]+[0]*(nv-1),A_eq=E,b_eq=np.zeros(E.shape[0]),A_ub=-H,b_ub=np.zeros(H.shape[0]),bounds=[(-12,12)]*nv,method='highs',options={'threads':1})
        if log:print(idx,branches,rep,ans.message,ans.fun,H.shape,flush=True)
        if not ans.success:return None
        if -ans.fun<.001:
            # Nonnegative roundings for A_ub and arbitrary for A_eq. Goal -X00.
            for den in (10**6,10**9,10**12,10**15):
                rr=[int(round(max(0,-y)*den/max(abs(x)for x in r.values()))) for y,r in zip(ans.ineqlin.marginals,R)]
                ee=[int(round(y*den/max(abs(x)for x in r.values()))) for y,r in zip(ans.eqlin.marginals,eq)]
                co=[0]*nv
                for ys,rs in ((rr,R),(ee,eq)):
                    for y,r in zip(ys,rs):
                        if y:
                            for k,v in r.items():co[k]+=y*v
                if co[0]+12*sum(abs(v)for v in co[1:])<0:
                    data={'tree':idx,'anchors':branches,'variables':keys,'dual':[(y,r)for ys,rs in ((rr,R),(ee,eq))for y,r in zip(ys,rs)if y],'residual':co}
                    print('EXACT',idx,branches,len(data['dual']),'den',den,flush=True)
                    return data
            return None
        Xs=[]
        for x in ans.x.reshape(len(keys),nt):
            M=np.zeros((8,8))
            for (i,j),v in zip(tri,x):M[i,j]=M[j,i]=v
            Xs.append(M)
        initial=len(R)
        for h in pos:
            M=sum(q*Xs[k] for k,q in h.items())
            vals,v=np.linalg.eigh(M)
            for num in np.flatnonzero(vals<-.0001):
                c=np.rint(1000*v[:,num]).astype(int)
                new(dot(h,pack(np.outer(c,c))))
        if len(R)==initial:return 'feas'
    return None
if __name__=='__main__':
    import warnings
    warnings.filterwarnings('ignore',message='Unrecognized options')
    idx=int(sys.argv[1]); name=sys.argv[2]
    for j in map(int,sys.argv[3:]):
        import os
        br=json.loads(os.environ.get('ASTRA_ANCESTORS','[]'))
        direction=json.loads(os.environ.get('ASTRA_SUPPORT','[0]'))
        if j>=0:br.append([*direction,j])
        d=experiment(idx,br,first=name in ('first','full'),full=name=='full',rounds=50)
        if isinstance(d,dict):Path(f'certificate-{idx}-{name}-{os.environ.get("ASTRA_TAG","")}{j}.json').write_text(json.dumps(d))
