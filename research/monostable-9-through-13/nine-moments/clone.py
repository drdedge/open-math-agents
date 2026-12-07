from basis import model,tri,cleaner,pack,dot
from residual import upper
from pathlib import Path
import numpy as np,sys,math,gzip,json
from scipy.sparse import coo_matrix,csc_matrix,vstack,block_diag
import clarabel,moment_base
def solve(k,j,s,name='f0'):
    moment_base.TREE=k
    keys,eq,ineq,pos=model(j,name);ineq=[dict(r)for r in sorted(set(tuple(sorted(r.items()))for r in ineq))]
    n=45*len(keys);f=keys.index((s,0,0))
    def sparse(rows):
        I=[];J=[];V=[]
        for i,row in enumerate(rows):
            m=max(abs(w)for w in row.values())
            for a,v in row.items():I.append(i);J.append(a);V.append(v/m)
        return coo_matrix((V,(I,J)),shape=(len(rows),n)).tocsc()
    E=sparse(eq);R=sparse(ineq)
    I=[];J=[];V=[]
    for h,fac in enumerate(pos):
        for t,(a,b)in enumerate(tri):
            for block,w in fac.items():I.append(h*45+b*(b+1)//2+a);J.append(block*45+t);V.append(-w*(1 if a==b else math.sqrt(2)))
    P=coo_matrix((V,(I,J)),shape=(len(pos)*45,n)).tocsc()
    I=[];J=[];V=[]
    for t in range(45):
        for a,w in ((t,3),(45*f+t,-4),(n+45*f+t,-4)):I.append(t);J.append(a);V.append(w)
    C=coo_matrix((V,(I,J)),shape=(45,2*n)).tocsc()
    norm=coo_matrix(([1.,1.],([0,0],[0,n])),shape=(1,2*n))
    A=vstack([block_diag([E,E]),C,norm,block_diag([-R,-R]),block_diag([P,P])],format='csc')
    be=np.zeros(A.shape[0]);ne=2*len(eq)+45;be[ne]=1
    cone=[clarabel.ZeroConeT(ne+1),clarabel.NonnegativeConeT(2*len(ineq)),*[clarabel.PSDTriangleConeT(9)for _ in range(2*len(pos))]]
    st=clarabel.DefaultSettings();st.verbose=False;st.max_threads=1;st.max_iter=120
    sol=clarabel.DefaultSolver(csc_matrix((2*n,2*n)),np.zeros(2*n),A,be,cone,st).solve()
    print('CLONE',k,j,s,name,sol.status,round(sol.solve_time,2),flush=True)
    if str(sol.status) in ('Solved','AlmostSolved'):return
    z=np.asarray(sol.z);den=10**52
    accum=np.zeros((2,n),dtype=object);terms=[[],[]]
    def add(c,row,y,tag):
        w=int(round(y*den))
        if not w:return
        for a,v in row.items():accum[c,a]+=w*v
        terms[c].append([w,*tag])
    for c in range(2):
        for a,row in enumerate(eq):add(c,row,-z[c*len(eq)+a]/max(abs(t)for t in row.values()),[0,a])
        for a,row in enumerate(ineq):add(c,row,max(0,z[ne+1+c*len(ineq)+a])/max(abs(t)for t in row.values()),[1,a])
        Y=z[ne+1+2*len(ineq)+c*45*len(pos):]
        for h,fac in enumerate(pos):
            M=np.zeros((9,9))
            for a,b in tri:M[a,b]=M[b,a]=Y[h*45+b*(b+1)//2+a]/(1 if a==b else math.sqrt(2))
            lam,U=np.linalg.eigh(M)
            for i in np.flatnonzero(lam>0):
                scale=10**12;v=[int(round(float(x)*scale))for x in U[:,i]]
                row=dot(fac,pack(np.outer(np.array(v,dtype=object),np.array(v,dtype=object))))
                d=math.gcd(*row.values());add(c,cleaner(row),lam[i]*d/scale**2,[2,h,v])
    ws=[int(round(-den*y))for y in z[2*len(eq):ne]]
    for t,v in enumerate(ws):accum[0,t]+=3*v;accum[:,45*f+t]-=4*v
    gaps=[-upper(a,keys)for a in accum.tolist()]
    print('GAP',*[float(v)/den for v in gaps],flush=True)
    if min(gaps)>0:
        data=dict(tree=k,j=j,name=name,selector=s,left=terms[0],right=terms[1],equal=ws)
        Path(f'clone-{k}-{name}-{s}-{j}.json.gz').write_bytes(gzip.compress(json.dumps(data,separators=(',',':')).encode(),mtime=0))
if __name__=='__main__':solve(*map(int,sys.argv[1:4]),sys.argv[4] if len(sys.argv)>4 else 'f0')
