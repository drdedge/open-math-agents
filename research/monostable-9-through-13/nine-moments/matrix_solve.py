import numpy as np, sys, math, importlib.util, json, time
from fractions import Fraction as Q
from itertools import combinations
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from pathlib import Path
from moment_base import TREES,rows
tri=[(i,j) for i in range(9) for j in range(i,9)]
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
    keys=[('X',)]+[(k,0,0)for k in range(9)]
    ijs=[(0,i)for i in range(1,10)] if first else []
    if name.startswith(('f','a','b')):
        if name not in ['first','full']:
            xs=list(map(int,name.split('_')[0][1:]))
            ijs=[(0,i+1)for i in xs]+[(i+1,i+1)for i in xs]
    if full:ijs+=[(i,j)for i in range(1,10) for j in range(i,10)]
    for i,j in ijs:
        keys.extend((k,i,j)for k in range(9)if k+1 not in (i,j))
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
    def total(i,j):return add(*[(1,var(k,i,j))for k in range(9)])
    identities=[add((1,total(0,0)),(-3,{0:1}))]
    for k in range(9):
        m=var(k,0,0)
        pos+=[m,add((3,{0:1}),(-4,m))]
    for i,j in ijs:
        if i==0:identities.append(add((1,total(i,j)),(-3,{0:1})))
        if i==j:pos.append(add((6,{0:1}),(-1,total(i,i))))
        for k in range(9):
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
        for k in range(9):
            if k+1==i:continue
            for t in (1,2,3):
                pos.append(add((1,var(k,i,i)),(-2*t,var(k,0,i)),(t*t,var(k,0,0))))
    if name.startswith('b'):
        _,faces,num,den,orientation=name.split('_')
        positive_side=int(orientation)
        assert positive_side in (1,-1)
        pos.append(add(*[(positive_side*int(den),var(int(k),0,0)) for k in faces],(-positive_side*int(num),{0:1})))
    if name.startswith(('a','m')):
        from moment_base import adjacencies
        from ranges import scalar_rows
        pos.extend(scalar_rows(keys,adjacencies()))
    for h in identities:
        eq.extend(dot(h,{t:1}) for t in range(nt))
    for i,j in [(0,0),*ijs]:
        for a in range(9):
            T={}
            for k in range(9):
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
        for a in range(9):new(dot(h,{pairs[a,a]:1}))
    from rules import ray_rows
    for r in ray_rows(keys,branches[0][-1]):new(r)
    if name.startswith(('a','m')):
        from moment_base import adjacencies,probes
        from ranges import ray_range_rows
        for r in ray_range_rows(keys,branches[0][-1],adjacencies()):new(r)
    if name.startswith('m'):
        from mixed_rays import mixed_ray_rows
        for r in mixed_ray_rows(keys,probes(branches[0][-1]),xs):new(r)
    if name.startswith("a"):
        from rules import apex_rows
        for r in apex_rows(keys,branches[0][-1]):new(r)
    def sparse(A):
        r=[];c=[];v=[]
        for i,vec in enumerate(A):
            den=max(abs(x)for x in vec.values())
            for j,x in vec.items():r.append(i);c.append(j);v.append(x/den)
        return coo_matrix((v,(r,c)),shape=(len(A),nv)).tocsr()
    R=[dict(r) for r in sorted(set(tuple(sorted(r.items())) for r in R))]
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
    blocks=[]
    for h in xs:
        for face in range(9):
            if face==h:continue
            blocks.append([K[face,0,0],K[face,0,h+1],K[face,h+1,h+1]])
    for block in blocks:
        rr=[];cc=[];vv=[]
        for j in range(18):
            for i in range(j+1):
                key=block[i//9+j//9]
                local=pairs[tuple(sorted((i%9,j%9)))]
                rr.append(j*(j+1)//2+i);cc.append(45*key+local);vv.append(-(1 if i==j else math.sqrt(2)))
        Ps.append(coo_matrix((vv,(rr,cc)),shape=(171,nv)))
    A=vstack([E,eq_extra,-H,*Ps],format='csc')
    b=np.r_[np.zeros(E.shape[0]),1.,np.zeros(H.shape[0]+nt*len(pos)+171*len(blocks))]
    cones=[clarabel.ZeroConeT(E.shape[0]+1),clarabel.NonnegativeConeT(H.shape[0]),*[clarabel.PSDTriangleConeT(9)for h in pos],*[clarabel.PSDTriangleConeT(18)for _ in blocks]]
    st=clarabel.DefaultSettings();st.verbose=False;st.max_threads=1;st.max_iter=120
    sol=clarabel.DefaultSolver(csc_matrix((nv,nv)),np.zeros(nv),A,b,cones,st).solve()
    print('SDP',idx,branches,name,sol.status,sol.iterations,round(sol.solve_time,4),flush=True)
    if str(sol.status)in ('Solved','AlmostSolved'):
        from moment_base import EXTRA
        prefix='' if not EXTRA else 'cond-'+ '-'.join(str(a[-1])for a in EXTRA)+'-'
        np.savez(prefix+'local-candidate-%s-%s-%s.npz'%(idx,name,branches[-1][-1]),xs=np.asarray(sol.x).reshape(len(keys),nt))
        return 'feas'
    # The semidefinite dual blocks supply supporting rank-one cuts. Their
    # validity needs only integer directions, independent of solver status.
    Y=sol.z[E.shape[0]+1+H.shape[0]:]
    # Recover a dual ray directly. Its residual is independently checked
    # under |lifted Gram entries|<=12, with X00 exactly 1.
    proofrows=[]
    tags=[]
    z=np.asarray(sol.z)
    for es,ys in [(eq,-z[:len(eq)]),(R,z[len(eq)+1:len(eq)+1+len(R)])]:
        for ri,(row,y) in enumerate(zip(es,ys,strict=True)):
            w=y/max(abs(v)for v in row.values())
            if es is R:w=max(0,w)
            if w:
                proofrows.append((w,row));tags.append([0 if es is eq else 1,ri])
    for jj,h in enumerate(pos):
        T=np.zeros((9,9))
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
            proofrows.append((ev[k]*div/length**2,cleaner(r)));tags.append([2,jj,cq])
    for jj,block in enumerate(blocks):
        a=np.zeros((18,18))
        for j in range(18):
            for i in range(j+1):
                a[i,j]=a[j,i]=Y[45*len(pos)+171*jj+j*(j+1)//2+i]/(1 if i==j else math.sqrt(2))
        ev,V=np.linalg.eigh(a)
        for k in np.flatnonzero(ev>0):
            length=10**14
            v=[int(round(float(u)*length)) for u in V[:,k]]
            r={}
            for j in range(18):
                for i in range(j+1):
                    key=45*block[i//9+j//9]+pairs[tuple(sorted((i%9,j%9)))]
                    r[key]=r.get(key,0)+v[i]*v[j]*(1 if i==j else 2)
            div=math.gcd(*r.values()) or 1
            proofrows.append((ev[k]*div/length**2,cleaner(r)));tags.append([3,jj,v])
    for cutoff in (1e-7,1e-10,0):
        den=10**55;resid=[0]*nv;pr=[]
        tagged=[]
        for tag,(y,r) in zip(tags,proofrows):
            if abs(y)*max(abs(t)for t in r.values())<=cutoff:continue
            w=int(round(y*den))
            if w:
                pr.append((w,r));tagged.append([w,*tag])
                for k,t in r.items():resid[k]+=w*t
        from residual import upper
        if upper(resid,keys)<0:
            print('EXACT SDP',idx,branches,len(pr),flush=True)
            import gzip
            from moment_base import EXTRA
            info=dict(tree=idx,extra=EXTRA,j=branches[0][1],name=name,terms=tagged)
            prefix='dual' if not EXTRA else 'cond-'+ '-'.join(str(a[-1])for a in EXTRA)
            Path(f'{prefix}-{idx}-{name}-{branches[0][1]}.json.gz').write_bytes(gzip.compress(json.dumps(info).encode(),mtime=0))
            return 'certified'
    print('direct dual components',resid[0]/den,sum(map(abs,resid[1:]))/den,z[len(eq)],max(abs(z)),sol.r_dual,flush=True)
    print('direct dual gap',(-resid[0]-12*sum(map(abs,resid[1:])))/den,flush=True)
    if name.endswith("stop"):return None
if __name__=='__main__':
    import warnings
    warnings.filterwarnings('ignore',message='Unrecognized options')
    idx=int(sys.argv[1]); name=sys.argv[2]
    if idx in (278,279,280,281,282,283,284):sys.exit(0)
    if idx in (252,253) and name=='a01' and not Path('clone-205-test.done').exists():
        from clone import solve as nested
        import moment_base
        nested(205,8,5,'f0')
        moment_base.TREE=idx
        Path('clone-205-test.done').write_text('finished')
    if idx in (253,254) and name=='a01' and not Path('condition-205-f0.done').exists():
        from conditional import sweep as secondary
        secondary(205,8,'f0')
        Path('condition-205-f0.done').write_text('finished')
    for j in map(int,sys.argv[3:]):
        import os
        br=json.loads(os.environ.get('ASTRA_ANCESTORS','[]'))
        direction=json.loads(os.environ.get('ASTRA_SUPPORT','[0]'))
        if j>=0:br.append([*direction,j])
        d=experiment(idx,br,first=name in ('first','full'),full=name=='full',rounds=50)
        if isinstance(d,dict):Path(f'certificate-{idx}-{name}-{os.environ.get("ASTRA_TAG","")}{j}.json').write_text(json.dumps(d))
