from edge_model import *
import numpy as np,math,sys,json,gzip,clarabel
from pathlib import Path
from scipy.sparse import coo_matrix,csc_matrix,vstack
def solve(j,name,edge):
    keys,eq,rs,pos=edge_model(j,name,edge);n=len(keys)*45;nv=2*n
    def matrix(rows):
        I=[];J=[];V=[]
        for i,r in enumerate(rows):
            den=max(map(abs,r.values()))
            for j,v in r.items():I.append(i);J.append(j);V.append(v/den)
        return coo_matrix((V,(I,J)),shape=(len(rows),nv)).tocsc()
    blocks=[]
    for h in pos:
        I=[];J=[];V=[]
        for z,(a,b) in enumerate(tri):
            for k,c in h.items():
                I.append(b*(b+1)//2+a);J.append(45*k+z);V.append(-c*(math.sqrt(2) if a!=b else 1))
        blocks.append(coo_matrix((V,(I,J)),shape=(45,nv)))
    E=matrix(eq);R=matrix(rs)
    a=vstack((E,matrix([{0:1,n:1}]),-R,*blocks),format='csc')
    b=np.zeros(a.shape[0]);b[len(eq)]=1
    settings=clarabel.DefaultSettings();settings.verbose=False;settings.max_threads=1
    cones=[clarabel.ZeroConeT(len(eq)+1),clarabel.NonnegativeConeT(len(rs)),*[clarabel.PSDTriangleConeT(9) for h in pos]]
    sol=clarabel.DefaultSolver(csc_matrix((nv,nv)),np.zeros(nv),a,b,cones,settings).solve()
    print(j,name,edge,sol.status,sol.solve_time,flush=True)
    if str(sol.status) in ('Solved','AlmostSolved'):
        np.save(f'edge-candidate-{name}-{j}-{edge}.npy',sol.x);return
    size=10**55;r=[0]*nv;tags=[]
    def accum(w,row,tag):
        if w:
            for k,y in row.items():r[k]+=w*y
            tags.append([w,*tag])
    z=sol.z
    for kind,start,rows,sign in [(0,0,eq,-1),(1,len(eq)+1,rs,1)]:
        for i,row in enumerate(rows):
            w=sign*z[start+i]/max(map(abs,row.values()))
            accum(round((max(0,w) if kind else w)*size),row,[kind,i])
    y=z[len(eq)+1+len(rs):]
    for i,h in enumerate(pos):
        m=np.zeros((9,9))
        for a,b in tri:m[a,b]=m[b,a]=y[45*i+b*(b+1)//2+a]/(math.sqrt(2) if a!=b else 1)
        ev,v=np.linalg.eigh(m)
        for q in np.flatnonzero(ev>0):
            direction=[round(t*10**14) for t in v[:,q]]
            row={45*k+t:c*direction[a]*direction[b]*(1 if a==b else 2) for k,c in h.items() for t,(a,b) in enumerate(tri)}
            div=math.gcd(*row.values())
            accum(round(size*ev[q]*div/10**28),cleaner(row),[2,i,direction])
    gap=-max(r[0],r[n])-12*(sum(map(abs,r))-abs(r[0])-abs(r[n]))
    if gap>0:
        data=dict(j=j,name=name,edge=edge,terms=tags)
        Path(f'edge-dual-{name}-{j}-{edge}.json.gz').write_bytes(gzip.compress(json.dumps(data).encode(),mtime=0))
    print('dual gap',gap,flush=True)
if __name__=='__main__':
    for edge in map(int,sys.argv[2:]):solve(6,sys.argv[1],edge)
